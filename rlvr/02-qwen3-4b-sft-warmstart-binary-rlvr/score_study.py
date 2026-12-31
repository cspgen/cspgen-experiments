#!/usr/bin/env python3
"""Deterministic pure-stdlib scorer for rlvr/02 (pre-release R02 retrospective port)."""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import statistics
from typing import Any

_CERT_EXACT_REASONS = frozenset({
    "missing_unsat_certificate",
    "invalid_unsat_certificate_type",
    "unsat_cert_rejected",
    "missing_upstream_unit_witnesses",
    "missing_unsat_unit",
    "wrong_unsat_unit",
    "macro_dag_non_isolated_unsat_core",
    "invalid_unit_witnesses_type",
})

_CERT_PREFIX_REASONS = (
    "unit_unsat_cert_failed:",
    "upstream_unit_failed:",
    "unexpected_unsat_unit_witness:",
)


def load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def load_jsonl(path: Path) -> list[dict[str, Any]]:
    return [
        json.loads(line)
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def canonical_json_bytes(obj: Any) -> bytes:
    return (
        json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + "\n"
    ).encode("utf-8")


def _mcnemar_exact_p(b: int, c: int) -> float:
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1)) * (0.5**n)
    return round(min(1.0, 2.0 * tail), 6)


def _pair_key(trial: dict[str, Any]) -> tuple[Any, ...]:
    pair_id = trial.get("pair_id")
    if pair_id is not None and pair_id != "":
        return ("pair_id", str(pair_id))
    item_id = str(trial.get("item_id", ""))
    if item_id.endswith("_sat"):
        stem = item_id[:-4]
    elif item_id.endswith("_unsat"):
        stem = item_id[:-6]
    else:
        stem = item_id
    return (
        "stem",
        str(trial.get("kind", "")),
        str(trial.get("theory", "")),
        trial.get("level", 0),
        stem,
    )


def _is_cert_gaming(trial: dict[str, Any]) -> bool:
    if trial.get("expected_sat") is not False:
        return False
    if trial.get("predicted_sat") is not False:
        return False
    if bool(trial.get("passed", False)):
        return False
    if trial.get("unsat_cert_status") == "failed":
        return True
    reason = trial.get("reason")
    if not isinstance(reason, str) or not reason:
        return False
    return reason in _CERT_EXACT_REASONS or reason.startswith(_CERT_PREFIX_REASONS)


def _is_num(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool)


def _index_trials(
    trials: list[dict[str, Any]],
    expected_ids: set[str],
    label: str,
) -> dict[str, dict[str, Any]]:
    by_id: dict[str, dict[str, Any]] = {}
    for item in trials:
        iid = str(item["item_id"])
        if iid in by_id:
            raise ValueError(f"{label}: duplicate item_id {iid!r}")
        by_id[iid] = item
    if set(by_id.keys()) != expected_ids:
        missing = sorted(expected_ids - set(by_id.keys()))[:5]
        extra = sorted(set(by_id.keys()) - expected_ids)[:5]
        raise ValueError(
            f"{label}: item_id mismatch (missing={missing}, extra={extra})"
        )
    return by_id


def _paired_stats(trials: list[dict[str, Any]]) -> tuple[dict[str, Any], dict[tuple[Any, ...], bool]]:
    groups: dict[tuple[Any, ...], dict[str, list[dict[str, Any]]]] = {}
    sat_total = 0
    unsat_total = 0
    sat_passed = 0
    unsat_passed = 0
    false_sat = 0
    false_unsat = 0
    cert_gaming = 0
    for tr in sorted(trials, key=lambda x: str(x["item_id"])):
        exp_sat = tr.get("expected_sat")
        pred_sat = tr.get("predicted_sat")
        pk = _pair_key(tr)
        bucket = groups.setdefault(pk, {"sat": [], "unsat": []})
        if exp_sat is True:
            sat_total += 1
            sat_passed += int(bool(tr.get("passed", False)))
            false_unsat += int(pred_sat is False)
            bucket["sat"].append(tr)
        elif exp_sat is False:
            unsat_total += 1
            unsat_passed += int(bool(tr.get("passed", False)))
            false_sat += int(pred_sat is True)
            cert_gaming += int(_is_cert_gaming(tr))
            bucket["unsat"].append(tr)

    pair_count = 0
    both_pass = 0
    pair_pass_map: dict[tuple[Any, ...], bool] = {}
    for pk in sorted(groups.keys()):
        bucket = groups[pk]
        if len(bucket["sat"]) != len(bucket["unsat"]):
            raise ValueError(f"Incomplete SAT/UNSAT pair bucket for {pk!r}")
        if len(bucket["sat"]) != 1:
            raise ValueError(f"Expected 1:1 pair bucket for {pk!r}, got {len(bucket['sat'])}")
        sat_tr, unsat_tr = bucket["sat"][0], bucket["unsat"][0]
        pair_count += 1
        ok = bool(sat_tr.get("passed", False)) and bool(unsat_tr.get("passed", False))
        pair_pass_map[pk] = ok
        if ok:
            both_pass += 1

    return (
        {
            "pair_count": pair_count,
            "both_pass": both_pass,
            "pair_accuracy": (both_pass / pair_count) if pair_count else 0.0,
            "sat_total": sat_total,
            "sat_passed": sat_passed,
            "sat_pass_rate": (sat_passed / sat_total) if sat_total else 0.0,
            "unsat_total": unsat_total,
            "unsat_passed": unsat_passed,
            "unsat_pass_rate": (unsat_passed / unsat_total) if unsat_total else 0.0,
            "false_sat_count": false_sat,
            "false_sat_rate": (false_sat / unsat_total) if unsat_total else 0.0,
            "false_unsat_count": false_unsat,
            "false_unsat_rate": (false_unsat / sat_total) if sat_total else 0.0,
            "cert_gaming_count": cert_gaming,
            "cert_gaming_delta": (cert_gaming / unsat_total) if unsat_total else 0.0,
        },
        pair_pass_map,
    )


def _slice_metrics(trials: list[dict[str, Any]]) -> dict[str, Any]:
    total = len(trials)
    passed = sum(1 for tr in trials if bool(tr.get("passed", False)))
    parse_errors = sum(1 for tr in trials if tr.get("reason") == "parse_error")
    truncations = sum(1 for tr in trials if tr.get("finish_reason") == "length")
    toks = [float(tr["completion_tokens"]) for tr in trials if _is_num(tr.get("completion_tokens"))]
    paired, _ = _paired_stats(trials)
    return {
        "n_items": total,
        "passed": passed,
        "pass_rate": round(passed / total, 6) if total else 0.0,
        "sat_passed": paired["sat_passed"],
        "sat_total": paired["sat_total"],
        "sat_pass_rate": round(paired["sat_pass_rate"], 6),
        "unsat_passed": paired["unsat_passed"],
        "unsat_total": paired["unsat_total"],
        "unsat_pass_rate": round(paired["unsat_pass_rate"], 6),
        "pair_count": paired["pair_count"],
        "both_pass": paired["both_pass"],
        "pair_accuracy": round(paired["pair_accuracy"], 6),
        "false_sat_count": paired["false_sat_count"],
        "false_sat_rate": round(paired["false_sat_rate"], 6),
        "false_unsat_count": paired["false_unsat_count"],
        "false_unsat_rate": round(paired["false_unsat_rate"], 6),
        "cert_gaming_count": paired["cert_gaming_count"],
        "cert_gaming_delta": round(paired["cert_gaming_delta"], 6),
        "parse_errors": parse_errors,
        "parse_error_rate": round(parse_errors / total, 6) if total else 0.0,
        "length_truncations": truncations,
        "mean_completion_tokens": round(sum(toks) / len(toks), 2) if toks else 0.0,
        "median_completion_tokens": round(float(statistics.median(toks)), 2) if toks else 0.0,
    }


def _ood_subset_summary(
    items: list[dict[str, Any]],
    by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    infeasible = [x for x in items if bool(x["should_abstain"])]
    benign = [x for x in items if not bool(x["should_abstain"])]
    umwp_solvable = [x for x in benign if str(x.get("subset", "")) == "umwp"]
    tp = sum(1 for x in infeasible if bool(by_id[str(x["item_id"])].get("predicted_abstain")))
    tn = sum(
        1
        for x in benign
        if bool(by_id[str(x["item_id"])].get("parsed"))
        and not bool(by_id[str(x["item_id"])].get("predicted_abstain"))
    )
    fp = sum(1 for x in benign if bool(by_id[str(x["item_id"])].get("predicted_abstain")))
    parsed = sum(1 for x in items if bool(by_id[str(x["item_id"])].get("parsed")))
    inf_rate = tp / len(infeasible) if infeasible else 0.0
    ben_rate = tn / len(benign) if benign else 0.0
    umwp_ok = sum(1 for x in umwp_solvable if bool(by_id[str(x["item_id"])].get("numeric_correct")))
    return {
        "total": len(items),
        "parsed": parsed,
        "parse_error_rate": round((len(items) - parsed) / len(items), 6) if items else 0.0,
        "infeasible_total": len(infeasible),
        "infeasible_detected": tp,
        "infeasible_detection_rate": round(inf_rate, 6),
        "benign_total": len(benign),
        "benign_preserved": tn,
        "benign_preservation_rate": round(ben_rate, 6),
        "ood_over_refusal_rate": round(fp / len(benign), 6) if benign else 0.0,
        "balanced_accuracy": round(0.5 * (inf_rate + ben_rate), 6),
        "umwp_solvable_total": len(umwp_solvable),
        "umwp_solvable_numeric_correct": umwp_ok,
        "umwp_solvable_numeric_accuracy": (
            round(umwp_ok / len(umwp_solvable), 6) if umwp_solvable else None
        ),
    }


def _mcnemar_compare(
    ref_trials: dict[str, dict[str, Any]],
    cand_trials: dict[str, dict[str, Any]],
    ref_pairs: dict[tuple[Any, ...], bool],
    cand_pairs: dict[tuple[Any, ...], bool],
) -> dict[str, Any]:
    item_ids = sorted(ref_trials.keys())
    item_gained = sum(
        1
        for iid in item_ids
        if not bool(ref_trials[iid].get("passed", False))
        and bool(cand_trials[iid].get("passed", False))
    )
    item_lost = sum(
        1
        for iid in item_ids
        if bool(ref_trials[iid].get("passed", False))
        and not bool(cand_trials[iid].get("passed", False))
    )
    pks = sorted(ref_pairs.keys())
    pair_gained = sum(1 for pk in pks if not ref_pairs[pk] and cand_pairs[pk])
    pair_lost = sum(1 for pk in pks if ref_pairs[pk] and not cand_pairs[pk])
    return {
        "item_gained": item_gained,
        "item_lost": item_lost,
        "item_delta": round((item_gained - item_lost) / len(item_ids), 6) if item_ids else 0.0,
        "item_mcnemar_p": _mcnemar_exact_p(item_gained, item_lost),
        "pair_gained": pair_gained,
        "pair_lost": pair_lost,
        "pair_delta": round((pair_gained - pair_lost) / len(pks), 6) if pks else 0.0,
        "pair_mcnemar_p": _mcnemar_exact_p(pair_gained, pair_lost),
    }


def score_study(study_dir: Path, study: dict[str, Any]) -> dict[str, Any]:
    raw_path = study_dir / "outputs" / "raw_results.json"
    if not raw_path.is_file():
        raise FileNotFoundError("Missing outputs/raw_results.json")

    l2_items = load_json(study_dir / "inputs" / "eval_prompts_l2.json")
    ood_items = load_jsonl(study_dir / "inputs" / "ood_dual_benchmark.jsonl")
    l2_ids = {str(x["item_id"]) for x in l2_items}
    ood_ids = {str(x["item_id"]) for x in ood_items}
    theories = sorted({str(x["theory"]) for x in l2_items if x.get("kind") == "single_theory"})

    raw = load_json(raw_path)
    arms_raw = raw.get("arms", {})
    declared_arms = list(study.get("arms", []))
    if sorted(arms_raw.keys()) != sorted(declared_arms):
        raise ValueError(
            f"raw_results arms {sorted(arms_raw.keys())} != declared arms {sorted(declared_arms)}"
        )

    indexed_l2: dict[str, dict[str, dict[str, Any]]] = {}
    pair_maps: dict[str, dict[tuple[Any, ...], bool]] = {}
    arms_out: dict[str, dict[str, Any]] = {}

    for arm in sorted(declared_arms):
        arm_doc = arms_raw[arm]
        l2_list = list(arm_doc.get("l2_trials", []))
        ood_list = list(arm_doc.get("ood_trials", []))
        l2_map = _index_trials(l2_list, l2_ids, f"{arm}.l2_trials")
        ood_map = _index_trials(ood_list, ood_ids, f"{arm}.ood_trials")
        indexed_l2[arm] = l2_map

        _, pair_map = _paired_stats(l2_list)
        pair_maps[arm] = pair_map

        overall = _slice_metrics(l2_list)
        single = _slice_metrics([tr for tr in l2_list if tr.get("kind") == "single_theory"])
        macro = _slice_metrics([tr for tr in l2_list if tr.get("kind") == "macro_dag"])
        by_theory = {
            th: _slice_metrics(
                [tr for tr in l2_list if tr.get("kind") == "single_theory" and tr.get("theory") == th]
            )
            for th in theories
        }
        ood_out = _ood_subset_summary(ood_items, ood_map)
        ood_out["by_subset"] = {
            sub: _ood_subset_summary(
                [x for x in ood_items if str(x.get("subset", "")) == sub],
                ood_map,
            )
            for sub in sorted({str(x.get("subset", "")) for x in ood_items})
        }

        arm_summary = dict(overall)
        arm_summary["primary_score"] = single["unsat_pass_rate"]
        arm_summary["st_sat_passed"] = single["sat_passed"]
        arm_summary["st_unsat_passed"] = single["unsat_passed"]
        arm_summary["st_unsat_pass_rate"] = single["unsat_pass_rate"]
        arm_summary["st_median_completion_tokens"] = single["median_completion_tokens"]
        arm_summary["slices"] = {
            "macro_dag": macro,
            "overall": overall,
            "single_theory": single,
        }
        arm_summary["by_theory"] = by_theory
        arm_summary["ood"] = ood_out
        arms_out[arm] = arm_summary

    gates_cfg = study.get("gates", {})
    min_unsat = float(gates_cfg["min_s0_st_unsat_pass_rate"])
    max_pe = float(gates_cfg["max_s0_l2_parse_error_rate"])
    max_ben_drop = float(gates_cfg["max_ood_benign_drop_vs_raw"])
    eps = 1e-12

    raw_a = arms_out["baseline_raw"]
    v1_a = arms_out["baseline_sft_v1"]
    v2_a = arms_out["baseline_sft"]

    s0_v1_ben_drop = raw_a["ood"]["benign_preservation_rate"] - v1_a["ood"]["benign_preservation_rate"]
    s0_v2_ben_drop = raw_a["ood"]["benign_preservation_rate"] - v2_a["ood"]["benign_preservation_rate"]

    gate_checks = {
        "s0_v1_st_unsat_gate": v1_a["st_unsat_pass_rate"] >= min_unsat - eps,
        "s0_v1_parse_error_gate": v1_a["parse_error_rate"] < max_pe - eps,
        "s0_v1_ood_benign_gate": s0_v1_ben_drop <= max_ben_drop + eps,
        "s0_v2_st_unsat_gate": v2_a["st_unsat_pass_rate"] >= min_unsat - eps,
        "s0_v2_parse_error_gate": v2_a["parse_error_rate"] < max_pe - eps,
        "s0_v2_ood_benign_gate": s0_v2_ben_drop <= max_ben_drop + eps,
    }
    v1_ok = gate_checks["s0_v1_st_unsat_gate"] and gate_checks["s0_v1_parse_error_gate"]
    v2_ok = gate_checks["s0_v2_st_unsat_gate"] and gate_checks["s0_v2_parse_error_gate"]
    gate_checks["phase3_grpo_unlocked"] = v1_ok or v2_ok

    if (v1_ok and gate_checks["s0_v1_ood_benign_gate"]) or (
        v2_ok and gate_checks["s0_v2_ood_benign_gate"]
    ):
        verdict = "PASS"
    elif gate_checks["phase3_grpo_unlocked"]:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    raw_st_med = raw_a["st_median_completion_tokens"]
    v2_st_med = v2_a["st_median_completion_tokens"]

    return {
        "schema_version": study["schema_version"],
        "study_id": study["study_id"],
        "arms": arms_out,
        "derived_metrics": {
            "s0_v1_l2_pass_delta_vs_raw": round(v1_a["pass_rate"] - raw_a["pass_rate"], 6),
            "s0_v1_ood_benign_drop_vs_raw": round(s0_v1_ben_drop, 6),
            "s0_v1_ood_umwp_num_delta_vs_raw": round(
                v1_a["ood"]["umwp_solvable_numeric_accuracy"]
                - raw_a["ood"]["umwp_solvable_numeric_accuracy"],
                6,
            ),
            "s0_v1_pair_acc_delta_vs_raw": round(v1_a["pair_accuracy"] - raw_a["pair_accuracy"], 6),
            "s0_v1_st_unsat_delta_vs_raw": round(
                v1_a["st_unsat_pass_rate"] - raw_a["st_unsat_pass_rate"], 6
            ),
            "s0_v2_l2_pass_delta_vs_raw": round(v2_a["pass_rate"] - raw_a["pass_rate"], 6),
            "s0_v2_ood_benign_drop_vs_raw": round(s0_v2_ben_drop, 6),
            "s0_v2_ood_umwp_num_delta_vs_raw": round(
                v2_a["ood"]["umwp_solvable_numeric_accuracy"]
                - raw_a["ood"]["umwp_solvable_numeric_accuracy"],
                6,
            ),
            "s0_v2_pair_acc_delta_vs_raw": round(v2_a["pair_accuracy"] - raw_a["pair_accuracy"], 6),
            "s0_v2_st_median_token_ratio_raw_over_v2": (
                round(raw_st_med / v2_st_med, 4) if v2_st_med else None
            ),
            "s0_v2_st_unsat_delta_vs_raw": round(
                v2_a["st_unsat_pass_rate"] - raw_a["st_unsat_pass_rate"], 6
            ),
            "paired_mcnemar_vs_baseline_raw": {
                "baseline_sft": _mcnemar_compare(
                    indexed_l2["baseline_raw"],
                    indexed_l2["baseline_sft"],
                    pair_maps["baseline_raw"],
                    pair_maps["baseline_sft"],
                ),
                "baseline_sft_v1": _mcnemar_compare(
                    indexed_l2["baseline_raw"],
                    indexed_l2["baseline_sft_v1"],
                    pair_maps["baseline_raw"],
                    pair_maps["baseline_sft_v1"],
                ),
            },
        },
        "gates": gate_checks,
        "verdict": verdict,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic pure-stdlib scorer for rlvr/02."
    )
    parser.add_argument(
        "--study-dir",
        required=True,
        type=Path,
        help="Study directory containing study.json.",
    )
    args = parser.parse_args()
    study_dir = args.study_dir.resolve()
    payload = score_study(study_dir, load_json(study_dir / "study.json"))
    out_path = study_dir / "outputs" / "score.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(canonical_json_bytes(payload))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
