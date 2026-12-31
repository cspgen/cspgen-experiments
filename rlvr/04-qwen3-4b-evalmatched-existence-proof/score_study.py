#!/usr/bin/env python3
"""Deterministic pure-stdlib scorer for R04 (rlvr/04) existence proof."""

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
        sp, up = st["sat"], st["unsat"]
        pair_pass_map[stem] = sp and up
        if sp and up:
            both_pass += 1
        elif sp and not up:
            sat_only += 1
        elif not sp and up:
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
    umwp_solvable = [
        x for x in benign if str(x.get("subset", "")) == "umwp"
    ]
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
) -> None:
    ref_eval = load_json(study_dir / "inputs" / "baseline_raw_eval_report.json")
    ref_l2 = {str(t["item_id"]): bool(t["passed"]) for t in ref_eval["trials"]}
    for iid, expected_pass in ref_l2.items():
        if bool(base_l2[iid]["passed"]) != expected_pass:
            raise ValueError(
                f"baseline_raw l2 mismatch against frozen baseline_raw_eval_report.json at {iid!r}"
            )
    ref_ood = load_json(study_dir / "inputs" / "baseline_raw_ood_report.json")
    ref_ood_map = {str(t["item_id"]): bool(t["passed"]) for t in ref_ood["trials"]}
    for iid, expected_pass in ref_ood_map.items():
        if bool(base_ood[iid]["passed"]) != expected_pass:
            raise ValueError(
                f"baseline_raw ood mismatch against frozen baseline_raw_ood_report.json at {iid!r}"
            )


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
        raise FileNotFoundError(
            "Missing outputs/raw_results.json -- run Gate #0 and arm3_full_cert before verify."
        )

    l2_items = load_json(study_dir / "inputs" / "eval_prompts_l2.json")
    ood_items = load_jsonl(study_dir / "inputs" / "ood_dual_benchmark.jsonl")
    l2_ids = {str(x["item_id"]) for x in l2_items}
    ood_ids = {str(x["item_id"]) for x in ood_items}

    raw = load_json(raw_path)
    gates_cfg = study.get("gates", {})
    trained_theories = sorted(set(raw.get("trained_theories", [])))
    min_viable = int(gates_cfg.get("gate0_min_viable_theories", 2))
    if len(trained_theories) < min_viable or not set(trained_theories).issubset(
        set(ID_FIVE_THEORIES)
    ):
        raise ValueError(
            f"trained_theories must be >= {min_viable} theories from ID_FIVE_THEORIES, got {trained_theories!r}"
        )

    arms_raw = raw.get("arms", {})
    declared_arms = list(study.get("arms", []))
    if sorted(arms_raw.keys()) != sorted(declared_arms):
        raise ValueError(
            f"raw_results arms {sorted(arms_raw.keys())} != declared arms {sorted(declared_arms)}"
        )

    indexed_l2: dict[str, dict[str, dict[str, Any]]] = {}
    indexed_ood: dict[str, dict[str, dict[str, Any]]] = {}
    for arm in sorted(declared_arms):
        arm_doc = arms_raw[arm]
        indexed_l2[arm] = _index_trials(
            list(arm_doc.get("l2_trials", [])), l2_ids, f"{arm}.l2_trials"
        )
        indexed_ood[arm] = _index_trials(
            list(arm_doc.get("ood_trials", [])), ood_ids, f"{arm}.ood_trials"
        )

    _verify_baseline_parity(
        study_dir, indexed_l2["baseline_raw"], indexed_ood["baseline_raw"]
    )

    trained_set = set(trained_theories)
    dropped_id = sorted(set(ID_FIVE_THEORIES) - trained_set)
    slices_items = {
        "overall": l2_items,
        "id_trained": [
            x for x in l2_items if x.get("kind") == "single_theory" and x.get("theory") in trained_set
        ],
        "id_5theory": [
            x for x in l2_items if x.get("kind") == "single_theory" and x.get("theory") in set(ID_FIVE_THEORIES)
        ],
        "ood_dropped_id": [
            x for x in l2_items if x.get("kind") == "single_theory" and x.get("theory") in set(dropped_id)
        ],
        "ood_3theory": [
            x for x in l2_items if x.get("kind") == "single_theory" and x.get("theory") in set(OOD_THREE_THEORIES)
        ],
        "ood_macro_dag": [x for x in l2_items if x.get("kind") == "macro_dag"],
    }

    arms_out: dict[str, dict[str, Any]] = {}
    for arm in sorted(declared_arms):
        l2_map = indexed_l2[arm]
        ood_map = indexed_ood[arm]
        slice_scores = {
            name: _slice_metrics(sub_items, l2_map)
            for name, sub_items in sorted(slices_items.items())
        }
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
            "primary_score": slice_scores["id_trained"]["pass_rate"],
            "id_trained_pair_accuracy": slice_scores["id_trained"]["pair_accuracy"],
            "step_precedence_sat_invalid_witness": sp_sat_inv,
            "slices": slice_scores,
            "by_id_theory": by_theory,
            "ood": ood_summary,
        }

    base_id_items = slices_items["id_trained"]
    base_map = indexed_l2["baseline_raw"]
    arm3_map = indexed_l2["arm3_full_cert"]
    item_b = sum(
        1
        for m in base_id_items
        if not bool(base_map[str(m["item_id"])]["passed"])
        and bool(arm3_map[str(m["item_id"])]["passed"])
    )
    item_c = sum(
        1
        for m in base_id_items
        if bool(base_map[str(m["item_id"])]["passed"])
        and not bool(arm3_map[str(m["item_id"])]["passed"])
    )
    _, base_pairs = _pair_stats(base_id_items, base_map)
    _, arm3_pairs = _pair_stats(base_id_items, arm3_map)
    pair_b = sum(1 for k in base_pairs if not base_pairs[k] and arm3_pairs[k])
    pair_c = sum(1 for k in base_pairs if base_pairs[k] and not arm3_pairs[k])

    pass_delta = round(
        arms_out["arm3_full_cert"]["primary_score"]
        - arms_out["baseline_raw"]["primary_score"],
        6,
    )
    pair_delta = round(
        arms_out["arm3_full_cert"]["id_trained_pair_accuracy"]
        - arms_out["baseline_raw"]["id_trained_pair_accuracy"],
        6,
    )

    gate_checks = {
        "gate_id_trained_pass_delta": pass_delta >= float(gates_cfg.get("min_id_trained_pass_delta", 0.08)),
        "gate_id_trained_pair_acc_delta": pair_delta >= float(gates_cfg.get("min_id_trained_pair_acc_delta", 0.08)),
        "gate_id_trained_parse_error_rate": (
            arms_out["arm3_full_cert"]["slices"]["id_trained"]["parse_error_rate"]
            < float(gates_cfg.get("max_id_trained_parse_error_rate", 0.05))
        ),
        "gate_step_precedence_no_bleed": (
            arms_out["arm3_full_cert"]["step_precedence_sat_invalid_witness"]
            <= int(gates_cfg.get("max_step_precedence_sat_invalid_witness", 2))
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
        (
            gate_checks["gate_id_trained_pass_delta"]
            and gate_checks["gate_id_trained_pair_acc_delta"]
        )
        or (
            pair_delta > 0.0
            and pass_delta >= 0.0
            and gate_checks["gate_step_precedence_no_bleed"]
            and gate_checks["gate_ood_umwp_num"]
            and gate_checks["gate_ood_benign"]
        )
    ):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    return {
        "schema_version": study["schema_version"],
        "study_id": study["study_id"],
        "trained_theories": trained_theories,
        "dropped_id_theories": dropped_id,
        "arms": arms_out,
        "derived_metrics": {
            "id_trained_pass_delta": pass_delta,
            "id_trained_pair_acc_delta": pair_delta,
            "id_trained_item_mcnemar_gained": item_b,
            "id_trained_item_mcnemar_lost": item_c,
            "id_trained_item_mcnemar_p": _mcnemar_exact_p(item_b, item_c),
            "id_trained_pair_mcnemar_gained": pair_b,
            "id_trained_pair_mcnemar_lost": pair_c,
            "id_trained_pair_mcnemar_p": _mcnemar_exact_p(pair_b, pair_c),
        },
        "gates": gate_checks,
        "verdict": verdict,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic pure-stdlib scorer for rlvr/04."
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
