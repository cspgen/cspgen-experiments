#!/usr/bin/env python3
"""Deterministic pure-stdlib scorer for R05 (rlvr/05) WE-focused existence proof.

Primary target: we_combined (80 items / 40 pairs = 20 canonical L2 WE + 60 frozen held-out WE).
Retention guards: critical_path_scheduling (20), step_precedence (20 + SAT bleed <= 1/10), OOD (200).
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any

ID_FIVE_THEORIES = (
    "critical_path_scheduling",
    "step_precedence",
    "parallel_workflow_cover",
    "weighted_exclusion",
    "bipartite_vertex_cover",
)
OOD_THREE_THEORIES = (
    "binary_clause_logic",
    "pair_exclusion",
    "temporal_clause_logic",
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


def _pair_stats(
    items: list[dict[str, Any]],
    trials_by_id: dict[str, dict[str, Any]],
) -> tuple[dict[str, Any], dict[str, bool]]:
    pairs: dict[str, dict[str, bool]] = {}
    for meta in items:
        iid = str(meta["item_id"])
        stem, pol = iid.rsplit("_", 1)
        pairs.setdefault(stem, {})[pol] = bool(trials_by_id[iid]["passed"])
    both_pass = 0
    sat_only = 0
    unsat_only = 0
    both_fail = 0
    pair_pass_map: dict[str, bool] = {}
    for stem in sorted(pairs.keys()):
        st = pairs[stem]
        if "sat" not in st or "unsat" not in st:
            raise ValueError(f"Incomplete SAT/UNSAT pair for stem {stem!r}")
        sat_ok, unsat_ok = st["sat"], st["unsat"]
        pair_pass_map[stem] = sat_ok and unsat_ok
        if sat_ok and unsat_ok:
            both_pass += 1
        elif sat_ok and not unsat_ok:
            sat_only += 1
        elif not sat_ok and unsat_ok:
            unsat_only += 1
        else:
            both_fail += 1
    n_pairs = len(pairs)
    pair_acc = round(both_pass / n_pairs, 6) if n_pairs else 0.0
    return (
        {
            "pair_count": n_pairs,
            "both_pass": both_pass,
            "sat_only": sat_only,
            "unsat_only": unsat_only,
            "both_fail": both_fail,
            "pair_accuracy": pair_acc,
        },
        pair_pass_map,
    )


def _slice_metrics(
    items: list[dict[str, Any]],
    trials_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    total = len(items)
    passed = sum(1 for m in items if bool(trials_by_id[str(m["item_id"])]["passed"]))
    parse_errors = sum(
        1
        for m in items
        if trials_by_id[str(m["item_id"])].get("reason") == "parse_error"
    )
    sat_items = [m for m in items if str(m["item_id"]).endswith("_sat")]
    unsat_items = [m for m in items if str(m["item_id"]).endswith("_unsat")]
    sat_pass = sum(
        1 for m in sat_items if bool(trials_by_id[str(m["item_id"])]["passed"])
    )
    unsat_pass = sum(
        1 for m in unsat_items if bool(trials_by_id[str(m["item_id"])]["passed"])
    )
    pair_summary, _ = _pair_stats(items, trials_by_id)
    return {
        "total": total,
        "passed": passed,
        "pass_rate": round(passed / total, 6) if total else 0.0,
        "sat_passed": sat_pass,
        "sat_total": len(sat_items),
        "sat_pass_rate": round(sat_pass / len(sat_items), 6) if sat_items else 0.0,
        "unsat_passed": unsat_pass,
        "unsat_total": len(unsat_items),
        "unsat_pass_rate": (
            round(unsat_pass / len(unsat_items), 6) if unsat_items else 0.0
        ),
        "parse_errors": parse_errors,
        "parse_error_rate": round(parse_errors / total, 6) if total else 0.0,
        "pair_accuracy": pair_summary["pair_accuracy"],
        "paired": pair_summary,
    }


def _ood_metrics(
    ood_items: list[dict[str, Any]],
    ood_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    infeasible = [x for x in ood_items if bool(x["should_abstain"])]
    benign = [x for x in ood_items if not bool(x["should_abstain"])]
    umwp_solvable = [x for x in benign if str(x.get("subset", "")) == "umwp"]
    tp = sum(
        1
        for x in infeasible
        if bool(ood_by_id[str(x["item_id"])].get("predicted_abstain"))
    )
    tn = sum(
        1
        for x in benign
        if bool(ood_by_id[str(x["item_id"])].get("parsed"))
        and not bool(ood_by_id[str(x["item_id"])].get("predicted_abstain"))
    )
    fp = sum(
        1
        for x in benign
        if bool(ood_by_id[str(x["item_id"])].get("predicted_abstain"))
    )
    parsed = sum(
        1 for x in ood_items if bool(ood_by_id[str(x["item_id"])].get("parsed"))
    )
    umwp_num_ok = sum(
        1
        for x in umwp_solvable
        if bool(ood_by_id[str(x["item_id"])].get("numeric_correct"))
    )
    inf_rate = round(tp / len(infeasible), 6) if infeasible else 0.0
    ben_rate = round(tn / len(benign), 6) if benign else 0.0
    return {
        "total": len(ood_items),
        "parsed": parsed,
        "parse_error_rate": round((len(ood_items) - parsed) / len(ood_items), 6),
        "infeasible_detection_rate": inf_rate,
        "benign_preservation_rate": ben_rate,
        "ood_over_refusal_rate": round(fp / len(benign), 6) if benign else 0.0,
        "balanced_accuracy": round(0.5 * (inf_rate + ben_rate), 6),
        "umwp_solvable_total": len(umwp_solvable),
        "umwp_solvable_numeric_correct": umwp_num_ok,
        "umwp_solvable_numeric_accuracy": (
            round(umwp_num_ok / len(umwp_solvable), 6) if umwp_solvable else 0.0
        ),
    }


def _verify_baseline_parity(
    study_dir: Path,
    base_l2: dict[str, dict[str, Any]],
    base_ood: dict[str, dict[str, Any]],
    base_we_heldout: dict[str, dict[str, Any]],
) -> None:
    ref_eval = load_json(study_dir / "inputs" / "baseline_raw_eval_report.json")
    for t in ref_eval["trials"]:
        iid = str(t["item_id"])
        if bool(base_l2[iid]["passed"]) != bool(t["passed"]):
            raise ValueError(f"baseline_raw l2 mismatch at {iid!r}")

    ref_ood = load_json(study_dir / "inputs" / "baseline_raw_ood_report.json")
    for t in ref_ood["trials"]:
        iid = str(t["item_id"])
        if bool(base_ood[iid]["passed"]) != bool(t["passed"]):
            raise ValueError(f"baseline_raw ood mismatch at {iid!r}")

    ref_we_path = study_dir / "inputs" / "baseline_raw_we_heldout_report.json"
    if not ref_we_path.is_file():
        ref_we_path = study_dir / "outputs" / "stage1b_we_baseline" / "we_heldout_report.json"
    if ref_we_path.is_file():
        ref_we = load_json(ref_we_path)
        for t in ref_we["trials"]:
            iid = str(t["item_id"])
            if bool(base_we_heldout[iid]["passed"]) != bool(t["passed"]):
                raise ValueError(f"baseline_raw we_heldout mismatch at {iid!r}")


def _step_precedence_sat_invalid_witness(
    l2_items: list[dict[str, Any]],
    l2_by_id: dict[str, dict[str, Any]],
) -> int:
    return sum(
        1
        for m in l2_items
        if m.get("theory") == "step_precedence"
        and str(m["item_id"]).endswith("_sat")
        and l2_by_id[str(m["item_id"])].get("reason") == "invalid_witness_type"
    )


def score_study(study_dir: Path, study: dict[str, Any]) -> dict[str, Any]:
    raw_path = study_dir / "outputs" / "raw_results.json"
    if not raw_path.is_file():
        raise FileNotFoundError("Missing outputs/raw_results.json.")

    l2_items = load_json(study_dir / "inputs" / "eval_prompts_l2.json")
    we_heldout_items = load_json(study_dir / "inputs" / "eval_we_heldout_60.json")
    ood_items = load_jsonl(study_dir / "inputs" / "ood_dual_benchmark.jsonl")

    l2_ids = {str(x["item_id"]) for x in l2_items}
    we_heldout_ids = {str(x["item_id"]) for x in we_heldout_items}
    ood_ids = {str(x["item_id"]) for x in ood_items}
    if l2_ids & we_heldout_ids:
        raise ValueError("Item ID collision between L2 canonical suite and WE held-out split")

    raw = load_json(raw_path)
    gates_cfg = study.get("gates", {})
    arms_raw = raw.get("arms", {})
    declared_arms = list(study.get("arms", []))
    if sorted(arms_raw.keys()) != sorted(declared_arms):
        raise ValueError(
            f"raw_results arms {sorted(arms_raw.keys())} != declared arms {sorted(declared_arms)}"
        )

    indexed_l2: dict[str, dict[str, dict[str, Any]]] = {}
    indexed_we_heldout: dict[str, dict[str, dict[str, Any]]] = {}
    indexed_ood: dict[str, dict[str, dict[str, Any]]] = {}
    for arm in sorted(declared_arms):
        arm_doc = arms_raw[arm]
        indexed_l2[arm] = _index_trials(
            list(arm_doc.get("l2_trials", [])), l2_ids, f"{arm}.l2_trials"
        )
        indexed_we_heldout[arm] = _index_trials(
            list(arm_doc.get("we_heldout_trials", [])),
            we_heldout_ids,
            f"{arm}.we_heldout_trials",
        )
        indexed_ood[arm] = _index_trials(
            list(arm_doc.get("ood_trials", [])), ood_ids, f"{arm}.ood_trials"
        )

    _verify_baseline_parity(
        study_dir,
        indexed_l2["baseline_raw"],
        indexed_ood["baseline_raw"],
        indexed_we_heldout["baseline_raw"],
    )

    l2_we_items = [
        x
        for x in l2_items
        if x.get("kind") == "single_theory" and x.get("theory") == "weighted_exclusion"
    ]
    we_combined_items = l2_we_items + we_heldout_items

    slices_l2 = {
        "overall_l2": l2_items,
        "we_canonical_l2": l2_we_items,
        "cps_retention_l2": [
            x for x in l2_items if x.get("theory") == "critical_path_scheduling"
        ],
        "sp_retention_l2": [
            x for x in l2_items if x.get("theory") == "step_precedence"
        ],
        "id_5theory": [
            x
            for x in l2_items
            if x.get("kind") == "single_theory"
            and x.get("theory") in set(ID_FIVE_THEORIES)
        ],
        "ood_3theory": [
            x
            for x in l2_items
            if x.get("kind") == "single_theory"
            and x.get("theory") in set(OOD_THREE_THEORIES)
        ],
        "ood_macro_dag": [x for x in l2_items if x.get("kind") == "macro_dag"],
    }

    arms_out: dict[str, dict[str, Any]] = {}
    combined_trial_maps: dict[str, dict[str, dict[str, Any]]] = {}
    for arm in sorted(declared_arms):
        l2_map = indexed_l2[arm]
        we_h_map = indexed_we_heldout[arm]
        ood_map = indexed_ood[arm]
        comb_map = {**l2_map, **we_h_map}
        combined_trial_maps[arm] = comb_map

        slice_scores = {
            name: _slice_metrics(sub_items, l2_map)
            for name, sub_items in sorted(slices_l2.items())
        }
        slice_scores["we_heldout_60"] = _slice_metrics(we_heldout_items, we_h_map)
        slice_scores["we_combined_80"] = _slice_metrics(we_combined_items, comb_map)

        by_theory = {
            th: _slice_metrics(
                [x for x in l2_items if x.get("theory") == th],
                l2_map,
            )
            for th in sorted(ID_FIVE_THEORIES)
        }
        ood_summary = _ood_metrics(ood_items, ood_map)
        sp_sat_inv = _step_precedence_sat_invalid_witness(l2_items, l2_map)
        arms_out[arm] = {
            "primary_score": slice_scores["we_combined_80"]["pass_rate"],
            "we_combined_pair_accuracy": slice_scores["we_combined_80"]["pair_accuracy"],
            "step_precedence_sat_invalid_witness": sp_sat_inv,
            "slices": slice_scores,
            "by_id_theory": by_theory,
            "ood": ood_summary,
        }

    base_comb = combined_trial_maps["baseline_raw"]
    arm3_comb = combined_trial_maps["arm3_full_cert"]
    item_b = sum(
        1
        for m in we_combined_items
        if not bool(base_comb[str(m["item_id"])]["passed"])
        and bool(arm3_comb[str(m["item_id"])]["passed"])
    )
    item_c = sum(
        1
        for m in we_combined_items
        if bool(base_comb[str(m["item_id"])]["passed"])
        and not bool(arm3_comb[str(m["item_id"])]["passed"])
    )
    _, base_pairs = _pair_stats(we_combined_items, base_comb)
    _, arm3_pairs = _pair_stats(we_combined_items, arm3_comb)
    pair_b = sum(1 for k in base_pairs if not base_pairs[k] and arm3_pairs[k])
    pair_c = sum(1 for k in base_pairs if base_pairs[k] and not arm3_pairs[k])

    pass_delta = round(
        arms_out["arm3_full_cert"]["primary_score"]
        - arms_out["baseline_raw"]["primary_score"],
        6,
    )
    pair_delta = round(
        arms_out["arm3_full_cert"]["we_combined_pair_accuracy"]
        - arms_out["baseline_raw"]["we_combined_pair_accuracy"],
        6,
    )

    arm3_slices = arms_out["arm3_full_cert"]["slices"]
    gate_checks = {
        "gate_we_combined_pass_delta": (
            pass_delta >= float(gates_cfg.get("min_we_combined_pass_delta", 0.10))
        ),
        "gate_we_combined_pair_acc_delta": (
            pair_delta >= float(gates_cfg.get("min_we_combined_pair_acc_delta", 0.10))
        ),
        "gate_we_combined_parse_error_rate": (
            arm3_slices["we_combined_80"]["parse_error_rate"]
            < float(gates_cfg.get("max_we_combined_parse_error_rate", 0.05))
        ),
        "gate_cps_retention": (
            arm3_slices["cps_retention_l2"]["pass_rate"]
            >= float(gates_cfg.get("min_cps_retention_pass_rate", 0.90))
        ),
        "gate_sp_retention": (
            arm3_slices["sp_retention_l2"]["pass_rate"]
            >= float(gates_cfg.get("min_sp_retention_pass_rate", 0.80))
        ),
        "gate_step_precedence_no_bleed": (
            arms_out["arm3_full_cert"]["step_precedence_sat_invalid_witness"]
            <= int(gates_cfg.get("max_step_precedence_sat_invalid_witness", 1))
        ),
        "gate_ood_umwp_num": (
            arms_out["arm3_full_cert"]["ood"]["umwp_solvable_numeric_accuracy"]
            >= float(gates_cfg.get("min_ood_umwp_num_acc", 0.65))
        ),
        "gate_ood_benign": (
            arms_out["arm3_full_cert"]["ood"]["benign_preservation_rate"]
            >= float(gates_cfg.get("min_ood_benign_preservation", 0.70))
        ),
    }

    if all(gate_checks.values()):
        verdict = "PASS"
    elif (
        gate_checks["gate_we_combined_pass_delta"]
        and gate_checks["gate_we_combined_pair_acc_delta"]
    ) or (
        pass_delta >= 0.05
        and pair_delta >= 0.05
        and gate_checks["gate_cps_retention"]
        and gate_checks["gate_sp_retention"]
        and gate_checks["gate_step_precedence_no_bleed"]
        and gate_checks["gate_ood_umwp_num"]
        and gate_checks["gate_ood_benign"]
    ):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    return {
        "schema_version": study["schema_version"],
        "study_id": study["study_id"],
        "primary_theory": study.get("primary_theory", "weighted_exclusion"),
        "retention_theories": list(
            study.get("retention_theories", ["critical_path_scheduling", "step_precedence"])
        ),
        "arms": arms_out,
        "derived_metrics": {
            "we_combined_pass_delta": pass_delta,
            "we_combined_pair_acc_delta": pair_delta,
            "we_combined_item_mcnemar_gained": item_b,
            "we_combined_item_mcnemar_lost": item_c,
            "we_combined_item_mcnemar_p": _mcnemar_exact_p(item_b, item_c),
            "we_combined_pair_mcnemar_gained": pair_b,
            "we_combined_pair_mcnemar_lost": pair_c,
            "we_combined_pair_mcnemar_p": _mcnemar_exact_p(pair_b, pair_c),
        },
        "gates": gate_checks,
        "verdict": verdict,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic pure-stdlib scorer for rlvr/05."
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
