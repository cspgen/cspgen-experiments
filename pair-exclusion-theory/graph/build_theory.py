#!/usr/bin/env python3
"""Verify graph/theory_graph.json against live Lean sources and export read-only views.

Exports both:
- docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md (clean prose, standalone display formulas, numbered reasoning, tables)
- docs/LEAN_VERIFICATION_AUDIT.md (compact claim matrix, bug postmortem, dependency DAG, modules)

Pure stdlib, deterministic across PYTHONHASHSEEDs, and 7-bit ASCII only.

Limits: this script never runs Lean. It pins each .lean file by SHA-256 and checks that
cited symbols exist, but it cannot tell whether the prose says what a theorem states.
Build with lake and run graph/check_axioms.lean for the proofs themselves.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import hashlib
import html
import json
from pathlib import Path
import re
import sys

DECL_LINE_RE = re.compile(
    r"^\s*(?:private\s+)?(?:theorem|lemma|def|structure|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)"
)
NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
NS_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
SEC_OPEN_RE = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)

WORD_PATTERNS = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom": re.compile(r"\baxiom\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"\bextern\b"),
    "csimp": re.compile(r"\bcsimp\b"),
    "Lean.ofReduceBool": re.compile(r"\bLean\.ofReduceBool\b"),
    "Lean.trustCompiler": re.compile(r"\bLean\.trustCompiler\b"),
}
DECIDE_TACTIC_PATTERNS = (
    re.compile(r"\bby\s+decide\b"),
    re.compile(r"<;>\s*decide\b"),
    re.compile(r";\s*decide\b"),
)
STANDALONE_DECIDE_RE = re.compile(r"^\s*(?:[.|]\s*|\u00b7\s*)?decide\s*$", re.MULTILINE)
BUG_SYMBOL_CAP = 4

# Kept in code, not in the graph, so a status cannot be upgraded by editing the graph alone.
STATUSES_BY_KIND = {
    "definition": {"defined"},
    "theorem": {"proved", "partially_proved", "repaired"},
    "hand_proof": {"proved_by_hand"},
    "counterexample": {"proved", "refuted"},
    "bug_fix": {"repaired"},
    "code_ref": {"implemented"},
    "empirical_note": {"empirical_pre_ledger", "superseded"},
    "open_question": {"open"},
}
KINDS_REQUIRING_LEAN = {"theorem", "counterexample"}
ROW_STATUSES_REQUIRING_LEAN = {"proved", "partially_proved", "proved_by_hand"}
# What a settled result may depend on. partially_proved is allowed because a result can use
# only the proved part, so a reader still has to check that case.
LEAN_BASIS = {"defined", "proved", "partially_proved", "repaired"}
ALLOWED_BASIS = {
    "proved": LEAN_BASIS,
    "repaired": LEAN_BASIS,
    "proved_by_hand": LEAN_BASIS | {"proved_by_hand"},
}

THEORY_SECTIONS = {
    "definitions": [
        "def.predation_graph",
        "def.tau",
        "def.lmin",
        "def.split_regime",
        "def.deadlock",
        "def.venn_8vector",
    ],
    "universal": [
        "thm.capacity_lt_tau",
        "thm.parity",
        "thm.capacity_floor",
        "thm.capacity_slack",
        "thm.edgeless_satellites",
        "thm.bipartite_two_tau",
        "thm.venn_count",
        "thm.nu_pair_indicator",
        "thm.empty_lmin",
        "thm.split_characterization",
        "thm.k11_k12_lmin",
        "hand.path_counts",
        "thm.star_unsat_cap1",
    ],
    "deadlock": [
        "thm.tier1_soundness",
        "thm.tier23_soundness",
        "thm.two_shuttle_evacuation",
        "thm.csorba_theorem_3_1",
        "thm.deadlock_certificate",
        "thm.core_inequality",
    ],
    "slack_ladder": [
        "thm.slack_ladder_partial",
        "thm.slack_ladder_rung5",
    ],
    "macrodag": [
        "thm.macrodag_calibration",
    ],
}


def strip_lean_comments(text: str) -> str:
    """Replace Lean comments (-- ... and nested /- ... -/) with spaces while skipping string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
        elif ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def parse_lean_declarations(code_only: str, top_ns: str) -> set[str]:
    """Collect declaration names scoped relative to top_ns, tracking nested namespaces."""
    stack: list[tuple[str, str]] = []
    symbols: set[str] = set()

    def current_rel_prefix() -> str:
        parts = [name for kind, name in stack if kind == "ns" and name]
        if top_ns != "root" and parts and parts[0] == top_ns:
            parts = parts[1:]
        return ".".join(parts)

    for line in code_only.splitlines():
        m_ns = NS_OPEN_RE.match(line)
        if m_ns:
            stack.append(("ns", m_ns.group(1)))
            continue
        m_sec = SEC_OPEN_RE.match(line)
        if m_sec:
            stack.append(("sec", m_sec.group(1) or ""))
            continue
        m_end = NS_END_RE.match(line)
        if m_end and stack:
            end_name = m_end.group(1) or ""
            if end_name and stack[-1][1] == end_name:
                stack.pop()
            elif not end_name:
                stack.pop()
            continue
        m_decl = DECL_LINE_RE.match(line)
        if m_decl:
            decl = m_decl.group(1)
            prefix = current_rel_prefix()
            qualified = f"{prefix}.{decl}" if prefix else decl
            symbols.add(qualified)
    return symbols


def find_decide_tactics(code_only: str) -> list[int]:
    """Detect decide used as a proof tactic (including multiline `by\\n  decide` and bullet `decide`)."""
    hits: set[int] = set()
    for pat in DECIDE_TACTIC_PATTERNS:
        for m in pat.finditer(code_only):
            hits.add(code_only.count("\n", 0, m.start()) + 1)
    for m in STANDALONE_DECIDE_RE.finditer(code_only):
        hits.add(code_only.count("\n", 0, m.start()) + 1)
    return sorted(hits)


def check_balanced_braces(text: str) -> bool:
    depth = 0
    for i, ch in enumerate(text):
        bs = 0
        j = i - 1
        while j >= 0 and text[j] == "\\":
            bs += 1
            j -= 1
        if bs % 2 == 1:
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def md_escape_cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ").strip()


def mermaid_id(node_id: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", node_id)


def mermaid_label(text: str) -> str:
    cleaned = text.replace('"', "'").replace("[", "(").replace("]", ")").replace("\n", " ").strip()
    return f'"{cleaned}"'


def max_bipartite_matching(left_nodes: list[str], adj: dict[str, list[str]]) -> int:
    match_r: dict[str, str] = {}

    def dfs(u: str, seen: set[str]) -> bool:
        for v in adj.get(u, []):
            if v in seen:
                continue
            seen.add(v)
            if v not in match_r or dfs(match_r[v], seen):
                match_r[v] = u
                return True
        return False

    matched = 0
    for u in sorted(left_nodes):
        if dfs(u, set()):
            matched += 1
    return matched


def check_ascii_file(path: Path, errors: list[str]) -> None:
    if not path.exists():
        return
    raw = path.read_bytes()
    bad = [i for i, b in enumerate(raw) if b >= 128]
    if bad:
        errors.append(f"{path.name}: contains {len(bad)} non-ASCII byte(s) (first at offset {bad[0]})")


def check_gfm_tables(md_text: str, label: str, errors: list[str]) -> None:
    in_fence = False
    expected_cols = None
    for i, line in enumerate(md_text.splitlines(), start=1):
        if line.strip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if line.startswith("|") and line.rstrip().endswith("|"):
            cols = len(re.findall(r"(?<!\\)\|", line)) - 1
            if expected_cols is None:
                expected_cols = cols
            elif cols != expected_cols:
                errors.append(f"{label}:{i}: table column mismatch ({cols} != {expected_cols})")
        else:
            expected_cols = None


def verify_dag(nodes: list[str], edges: list[tuple[str, str]], label: str, errors: list[str]) -> None:
    node_set = set(nodes)
    indeg: dict[str, int] = {nid: 0 for nid in node_set}
    adj: dict[str, list[str]] = defaultdict(list)
    for src, dst in edges:
        if src not in node_set or dst not in node_set:
            errors.append(f"{label}: dangling edge {src!r} -> {dst!r}")
            continue
        adj[src].append(dst)
        indeg[dst] += 1
    q = deque(sorted(nid for nid, d in indeg.items() if d == 0))
    visited = 0
    while q:
        cur = q.popleft()
        visited += 1
        for nxt in sorted(adj[cur]):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q.append(nxt)
    if visited != len(node_set):
        cyc = sorted(nid for nid, d in indeg.items() if d > 0)
        errors.append(f"{label}: cycle detected involving {cyc}")


def verify_worked_example(ex: dict, errors: list[str]) -> None:
    adj = ex.get("adjacency", {})
    hubs = ex.get("hubs", [])
    isolated = set(ex.get("isolated", []))
    if len(hubs) != 3 or len(set(hubs)) != 3:
        errors.append("worked_example_tier1_fn: expected 3 distinct hubs")
        return

    hub_set = set(hubs)
    if set(adj.keys()) != hub_set:
        errors.append("worked_example_tier1_fn: adjacency keys must equal hubs")
    if ex.get("tau") != len(hubs):
        errors.append("worked_example_tier1_fn: tau must equal len(hubs)")
    if ex.get("capacity") != ex.get("tau"):
        errors.append("worked_example_tier1_fn: capacity must equal tau")

    hub_sets = {h: set(adj.get(h, [])) for h in hubs}
    all_nbrs = set().union(*hub_sets.values())

    if hub_set & isolated or all_nbrs & isolated or hub_set & all_nbrs:
        errors.append("worked_example_tier1_fn: hubs, isolated, and satellite neighbors must be disjoint")
    total_n = len(hub_set | isolated | all_nbrs)
    if total_n != ex.get("n"):
        errors.append(f"worked_example_tier1_fn: vertex count mismatch ({total_n} != {ex.get('n')})")

    undirected_edges = set()
    for h, nbrs in hub_sets.items():
        for v in nbrs:
            undirected_edges.add(tuple(sorted((h, v))))
    if len(undirected_edges) != ex.get("edge_count"):
        errors.append(
            f"worked_example_tier1_fn: edge_count mismatch ({len(undirected_edges)} != {ex.get('edge_count')})"
        )

    shared_all = sorted(set.intersection(*(hub_sets[h] for h in hubs)))
    private_all = sorted(all_nbrs - set(shared_all))
    priv_adj = {h: sorted(hub_sets[h] - set(shared_all)) for h in hubs}
    nu_priv_all = max_bipartite_matching(hubs, priv_adj)

    core = ex.get("core_analysis", {})
    expected_t1 = 2 * ex.get("tau", 0) + 1
    if core.get("tier1_threshold") != expected_t1:
        errors.append(f"worked_example_tier1_fn: tier1_threshold != {expected_t1}")
    if shared_all != sorted(core.get("shared_nodes", [])):
        errors.append(f"worked_example_tier1_fn: shared_nodes mismatch ({shared_all})")
    if private_all != sorted(core.get("private_nodes", [])):
        errors.append(f"worked_example_tier1_fn: private_nodes mismatch ({private_all})")
    if len(shared_all) != core.get("k_shared"):
        errors.append("worked_example_tier1_fn: k_shared mismatch")
    if nu_priv_all != core.get("nu_private"):
        errors.append(f"worked_example_tier1_fn: nu_private mismatch ({nu_priv_all} != {core.get('nu_private')})")
    if len(shared_all) + nu_priv_all != core.get("score"):
        errors.append("worked_example_tier1_fn: core score mismatch")
    if core.get("tier1_fires") != (core.get("score", 0) >= expected_t1):
        errors.append("worked_example_tier1_fn: tier1_fires inconsistent with score vs threshold")

    deg_min = min(len(hub_sets[h]) for h in hubs)
    if deg_min != ex.get("deg_min"):
        errors.append("worked_example_tier1_fn: deg_min mismatch")

    expected_pairs = {
        tuple(sorted((hubs[i], hubs[j])))
        for i in range(3)
        for j in range(i + 1, 3)
    }
    expected_t2 = 2 * (ex.get("tau", 0) - 1) + 1
    seen_pairs = set()
    s_counts = []
    pair_scores = []
    for row in ex.get("pair_analysis", []):
        u, v = row["pair"]
        if u == v or u not in hub_set or v not in hub_set:
            errors.append(f"worked_example_tier1_fn: invalid pair {row['pair']}")
            continue
        if row.get("tau2_threshold") != expected_t2:
            errors.append(f"worked_example_tier1_fn: pair {row['pair']} tau2_threshold != {expected_t2}")
        seen_pairs.add(tuple(sorted((u, v))))
        w = [h for h in hubs if h not in (u, v)][0]
        shared_uv = sorted(hub_sets[u] & hub_sets[v])
        if shared_uv != sorted(row["shared_nodes"]):
            errors.append(f"worked_example_tier1_fn: pair {row['pair']} shared mismatch ({shared_uv})")
        if len(shared_uv) != row["k_shared"]:
            errors.append(f"worked_example_tier1_fn: pair {row['pair']} k_shared mismatch")
        priv_u = len(hub_sets[u] - hub_sets[v])
        priv_v = len(hub_sets[v] - hub_sets[u])
        nu = (1 if priv_u >= 1 else 0) + (1 if priv_v >= 1 else 0)
        if nu != row["nu_private"]:
            errors.append(f"worked_example_tier1_fn: pair {row['pair']} nu mismatch ({nu} != {row['nu_private']})")
        if len(shared_uv) + nu != row["score"]:
            errors.append(f"worked_example_tier1_fn: pair {row['pair']} score mismatch")
        pair_scores.append(row["score"])
        s_counts.append(len((hub_sets[u] & hub_sets[v]) - hub_sets[w]))

    if seen_pairs != expected_pairs:
        errors.append("worked_example_tier1_fn: pair_analysis must cover all 3 distinct hub pairs")
    s_zeros = sum(1 for c in s_counts if c == 0)
    if s_zeros != ex.get("s_zeros"):
        errors.append(f"worked_example_tier1_fn: s_zeros mismatch ({s_zeros} != {ex.get('s_zeros')})")

    m_constr = len(all_nbrs)
    if m_constr != ex.get("m_constr"):
        errors.append(f"worked_example_tier1_fn: m_constr mismatch ({m_constr} != {ex.get('m_constr')})")
    # Zone order is (k3, s12, s23, s13, p1, p2, p3, iso) with hubs numbered as listed.
    zones = [(0, 1, 2), (0, 1), (1, 2), (0, 2), (0,), (1,), (2,)]
    touched = [tuple(i for i, h in enumerate(hubs) if v in hub_sets[h]) for v in sorted(all_nbrs)]
    expected_vec = [touched.count(z) for z in zones] + [len(isolated)]
    if ex.get("venn_8vector") != expected_vec:
        errors.append(f"worked_example_tier1_fn: venn_8vector mismatch ({expected_vec} != {ex.get('venn_8vector')})")
    if ex.get("tier2_fires") != (min(pair_scores) >= 6 and m_constr >= 7):
        errors.append("worked_example_tier1_fn: tier2_fires inconsistent")
    if ex.get("tier3_fires") != (min(pair_scores) == 5 and deg_min >= 5 and s_zeros <= 1):
        errors.append("worked_example_tier1_fn: tier3_fires inconsistent")


def verify_graph(study_dir: Path, data: dict) -> list[str]:
    errors: list[str] = []

    required_top = [
        "schema_version",
        "title",
        "theory",
        "lean_project",
        "code_repo",
        "datasets_repo",
        "references",
        "ontology",
        "modules",
        "nodes",
        "edges",
        "lmin_classification",
        "tau_le1_invariants",
        "worked_example_tier1_fn",
        "slack_ladder_spec",
        "classification_pipeline",
        "complexity_profile",
    ]
    for key in required_top:
        if key not in data:
            errors.append(f"missing top-level key: {key}")
    if errors:
        return errors

    if not str(data["code_repo"].get("url", "")).startswith("https://"):
        errors.append("code_repo.url must use https://")

    verify_worked_example(data["worked_example_tier1_fn"], errors)

    ont = data["ontology"]
    valid_kinds = set(ont["node_kinds"])
    valid_statuses = set(ont["statuses"])
    valid_rels = set(ont["relations"])
    valid_refs = set(data["references"].keys())

    # Validate structured tables
    for idx, row in enumerate(data["lmin_classification"]):
        for k in ("condition", "lmin", "status", "evidence"):
            if not row.get(k):
                errors.append(f"lmin_classification[{idx}]: missing {k}")
        if row.get("status") not in valid_statuses:
            errors.append(f"lmin_classification[{idx}]: invalid status {row.get('status')!r}")
    for idx, row in enumerate(data["tau_le1_invariants"]):
        for k in ("family", "structure", "lmin", "n_paths", "status", "note"):
            if not row.get(k):
                errors.append(f"tau_le1_invariants[{idx}]: missing {k}")
        if row.get("status") not in valid_statuses:
            errors.append(f"tau_le1_invariants[{idx}]: invalid status {row.get('status')!r}")
    for idx, row in enumerate(data["complexity_profile"]):
        for k in ("predicate", "model", "complexity", "note"):
            if not row.get(k):
                errors.append(f"complexity_profile[{idx}]: missing {k}")

    # Validate classification_pipeline DAG
    pipe = data["classification_pipeline"]
    pipe_ids = [pn.get("id", "") for pn in pipe.get("nodes", [])]
    if len(pipe_ids) != len(set(pipe_ids)):
        errors.append("classification_pipeline: duplicate node id")
    verify_dag(
        pipe_ids,
        [(pe["source"], pe["target"]) for pe in pipe.get("edges", [])],
        "classification_pipeline",
        errors,
    )

    lean_cfg = data["lean_project"]
    lean_root = study_dir / lean_cfg["path"]
    if not lean_root.is_dir():
        errors.append(f"Lean project directory missing: {lean_cfg['path']}")
        return errors

    toolchain_path = lean_root / "lean-toolchain"
    if not toolchain_path.exists():
        errors.append("missing lean-toolchain")
    else:
        actual_tc = toolchain_path.read_text(encoding="utf-8").strip()
        if actual_tc != lean_cfg["toolchain"]:
            errors.append(f"lean-toolchain mismatch: {actual_tc!r} != {lean_cfg['toolchain']!r}")

    lakefile_path = lean_root / "lakefile.toml"
    if not lakefile_path.exists():
        errors.append("missing lakefile.toml")
    else:
        lake_text = lakefile_path.read_text(encoding="utf-8")
        rev_m = re.search(r'rev\s*=\s*"([^"]+)"', lake_text)
        if not rev_m or rev_m.group(1) != lean_cfg["mathlib_rev"]:
            found = rev_m.group(1) if rev_m else None
            errors.append(f"lakefile.toml mathlib rev mismatch: {found!r} != {lean_cfg['mathlib_rev']!r}")

    discovered_lean = sorted(
        p.relative_to(lean_root).as_posix()
        for p in lean_root.rglob("*.lean")
        if ".lake" not in p.parts
    )
    module_entries = {}
    for mod in data["modules"]:
        mfile = mod["file"]
        if mfile in module_entries:
            errors.append(f"duplicate module entry: {mfile}")
        module_entries[mfile] = mod

    missing_in_ir = sorted(set(discovered_lean) - set(module_entries.keys()))
    extra_in_ir = sorted(set(module_entries.keys()) - set(discovered_lean))
    if missing_in_ir:
        errors.append(f".lean files missing from modules: {missing_in_ir}")
    if extra_in_ir:
        errors.append(f"modules entries not found on disk: {extra_in_ir}")

    for mfile, mod in sorted(module_entries.items()):
        if mfile not in discovered_lean:
            continue
        actual_sha = hashlib.sha256((lean_root / mfile).read_bytes()).hexdigest()
        if mod.get("sha256") != actual_sha:
            errors.append(
                f"{mfile}: sha256 {actual_sha} does not match modules entry {mod.get('sha256')}; "
                "re-audit the prose, rebuild, rerun the axiom check, then update the entry"
            )

    axiom_script = lean_cfg.get("axiom_check_script", "")
    if not axiom_script or not (study_dir / axiom_script).is_file():
        errors.append(f"lean_project.axiom_check_script not found: {axiom_script!r}")

    # Verify PairExclusion.lean imports every submodule
    root_lean = lean_root / "PairExclusion.lean"
    if root_lean.exists():
        imports = set(IMPORT_RE.findall(strip_lean_comments(root_lean.read_text(encoding="utf-8"))))
        expected_imports = {
            f.removesuffix(".lean").replace("/", ".")
            for f in discovered_lean
            if f != "PairExclusion.lean"
        }
        if imports != expected_imports:
            errors.append(f"PairExclusion.lean imports mismatch: {sorted(imports)} != {sorted(expected_imports)}")

    module_symbols: dict[str, set[str]] = {}
    for rel_file in discovered_lean:
        raw_text = (lean_root / rel_file).read_text(encoding="utf-8")
        code_only = strip_lean_comments(raw_text)
        top_ns = module_entries.get(rel_file, {}).get("namespace", "root")
        module_symbols[rel_file] = parse_lean_declarations(code_only, top_ns)
        for tok, pat in WORD_PATTERNS.items():
            hits = [i + 1 for i, line in enumerate(code_only.splitlines()) if pat.search(line)]
            if hits:
                errors.append(f"{rel_file}: forbidden token {tok!r} on lines {hits}")
        if lean_cfg.get("tier23_no_by_decide") and rel_file.endswith("Tier23Soundness.lean"):
            hits = find_decide_tactics(code_only)
            if hits:
                errors.append(f"{rel_file}: forbidden decide proof tactic on lines {hits}")

    all_symbols = set().union(*module_symbols.values())
    for table in ("lmin_classification", "tau_le1_invariants"):
        for idx, row in enumerate(data[table]):
            row_syms = row.get("lean_symbols", [])
            if row.get("status") in ROW_STATUSES_REQUIRING_LEAN and not row_syms:
                errors.append(f"{table}[{idx}]: status {row['status']!r} requires lean_symbols")
            for sym in row_syms:
                if sym not in all_symbols:
                    errors.append(f"{table}[{idx}]: Lean symbol {sym!r} not found")

    nodes_by_id: dict[str, dict] = {}
    for node in data["nodes"]:
        nid = node.get("id", "")
        if not nid:
            errors.append("node missing id")
            continue
        if nid in nodes_by_id:
            errors.append(f"duplicate node id: {nid}")
            continue
        nodes_by_id[nid] = node

        if node.get("kind") not in valid_kinds:
            errors.append(f"{nid}: invalid kind {node.get('kind')!r}")
        if node.get("status") not in valid_statuses:
            errors.append(f"{nid}: invalid status {node.get('status')!r}")
        elif node.get("status") not in STATUSES_BY_KIND.get(node.get("kind"), set()):
            errors.append(f"{nid}: status {node.get('status')!r} not allowed for kind {node.get('kind')!r}")
        if node.get("kind") in KINDS_REQUIRING_LEAN and not (node.get("lean") or {}).get("symbols"):
            errors.append(f"{nid}: kind {node['kind']!r} requires a Lean binding with symbols")
        if node.get("kind") == "hand_proof" and (node.get("lean") or not node.get("reasoning")):
            errors.append(f"{nid}: hand_proof requires written reasoning and no Lean binding")
        if not node.get("title") or not node.get("summary"):
            errors.append(f"{nid}: title and summary are required")

        fdisp = node.get("formula_display")
        if fdisp:
            if any(ord(ch) >= 128 for ch in fdisp):
                errors.append(f"{nid}: formula_display contains non-ASCII")
            if not check_balanced_braces(fdisp):
                errors.append(f"{nid}: formula_display has unbalanced braces: {fdisp!r}")

        for ref in node.get("refs", []):
            if ref not in valid_refs:
                errors.append(f"{nid}: unknown reference {ref!r}")

        lean_bind = node.get("lean")
        if lean_bind:
            mod_file = lean_bind.get("module")
            if mod_file not in module_entries:
                errors.append(f"{nid}: lean.module {mod_file!r} not in modules")
            else:
                expected_ns = module_entries[mod_file]["namespace"]
                if lean_bind.get("namespace") != expected_ns:
                    errors.append(
                        f"{nid}: lean.namespace {lean_bind.get('namespace')!r} != {expected_ns!r}"
                    )
                known_syms = module_symbols.get(mod_file, set())
                syms = lean_bind.get("symbols", [])
                if len(syms) != len(set(syms)):
                    errors.append(f"{nid}: duplicate entries in lean.symbols")
                for sym in syms:
                    if sym not in known_syms:
                        errors.append(f"{nid}: Lean symbol {sym!r} not found in {mod_file} (under ns {expected_ns})")

    # Verify THEORY_SECTIONS covers every definition, theorem, and hand-proof node exactly once
    listed_ids: list[str] = []
    for sec_ids in THEORY_SECTIONS.values():
        listed_ids.extend(sec_ids)
    expected_theory_ids = {
        nid for nid, n in nodes_by_id.items() if n["kind"] in ("definition", "theorem", "hand_proof")
    }
    if len(listed_ids) != len(set(listed_ids)):
        errors.append("THEORY_SECTIONS contains duplicate node IDs")
    if set(listed_ids) != expected_theory_ids:
        missing = sorted(expected_theory_ids - set(listed_ids))
        extra = sorted(set(listed_ids) - expected_theory_ids)
        errors.append(f"THEORY_SECTIONS mismatch: missing={missing}, extra={extra}")

    degree: dict[str, int] = {nid: 0 for nid in nodes_by_id}
    seen_edges: set[tuple[str, str, str]] = set()
    dag_edges: list[tuple[str, str]] = []
    for edge in data["edges"]:
        src = edge.get("source")
        dst = edge.get("target")
        rel = edge.get("rel")
        if src not in nodes_by_id:
            errors.append(f"edge source not found: {src!r}")
            continue
        if dst not in nodes_by_id:
            errors.append(f"edge target not found: {dst!r}")
            continue
        if rel not in valid_rels:
            errors.append(f"edge relation invalid: {rel!r} ({src} -> {dst})")
        if src == dst:
            errors.append(f"self-loop edge: {src} -> {dst}")
        key = (src, dst, rel or "")
        if key in seen_edges:
            errors.append(f"duplicate edge: {src} --{rel}--> {dst}")
        seen_edges.add(key)
        src_status = nodes_by_id[src].get("status")
        dst_status = nodes_by_id[dst].get("status")
        if rel == "depends_on" and dst_status not in ALLOWED_BASIS.get(src_status, {dst_status}):
            errors.append(f"{src}: status {src_status!r} cannot depend on {dst} (status {dst_status!r})")
        dag_edges.append((src, dst))
        degree[src] += 1
        degree[dst] += 1

    verify_dag(sorted(nodes_by_id.keys()), dag_edges, "theory_graph", errors)

    for nid, node in sorted(nodes_by_id.items()):
        if node["kind"] in ("bug_fix", "counterexample") and degree[nid] == 0:
            errors.append(f"orphan {node['kind']} node: {nid}")

    return errors


def fmt_refs(node: dict) -> str:
    refs = node.get("refs", [])
    if not refs:
        return ""
    return " " + " ".join(f"[{r}]" for r in refs)


def fmt_lean_binding(node: dict, lean_path: str, max_syms: int | None = None, more_note: str = "") -> str:
    lean_bind = node.get("lean")
    if not lean_bind:
        return "--"
    mod = lean_bind["module"]
    ns = lean_bind["namespace"]
    syms_list = lean_bind.get("symbols", [])
    truncated = False
    if max_syms is not None and len(syms_list) > max_syms:
        syms_list = syms_list[:max_syms]
        truncated = True
    syms = ", ".join(f"`{s}`" for s in syms_list)
    if truncated:
        syms += f" ({more_note})" if more_note else ""
    ns_note = f" (namespace `{ns}`)" if ns not in ("PairExclusion", "root") else ""
    return f"[`{mod}`]({lean_path}/{mod}){ns_note}: {syms}"


def fmt_code_binding(node: dict, code_repo: dict) -> str:
    code = node.get("code")
    if not code:
        return "--"
    url = f"{code_repo['url']}/blob/{code_repo['commit']}/{code['path']}"
    syms = code.get("symbols", [])
    link = f"[`{code['path']}`]({url})"
    if syms:
        return f"{link}: " + ", ".join(f"`{s}`" for s in syms)
    return link


def render_theory_entry(node: dict, lean_path: str) -> list[str]:
    out = [
        f"### {node['title']}{fmt_refs(node)} (`{node['status']}`)",
        "",
        node["summary"],
        "",
    ]
    if node.get("formula_display"):
        out.extend([
            "$$",
            node["formula_display"],
            "$$",
            "",
        ])
    elif node.get("formula_ascii"):
        out.extend([
            f"`{node['formula_ascii']}`",
            "",
        ])
    reasoning = node.get("reasoning", [])
    if reasoning:
        out.append("**Hand proof (not in Lean):**" if node["kind"] == "hand_proof" else "**Reasoning:**")
        for idx, step in enumerate(reasoning, start=1):
            out.append(f"{idx}. {step}")
        out.append("")
    if node.get("lean"):
        label = "Lean proof" if node["kind"] == "theorem" else "Lean"
        out.append(
            f"*{label}:* {fmt_lean_binding(node, lean_path, max_syms=6, more_note='full list in [LEAN_VERIFICATION_AUDIT.md](LEAN_VERIFICATION_AUDIT.md)')}"
        )
        out.append("")
    return out


def render_theory_md(data: dict) -> str:
    lean_cfg = data["lean_project"]
    lean_path = f"../{lean_cfg['path']}"
    code_repo = data["code_repo"]
    nodes_by_id = {n["id"]: n for n in data["nodes"]}

    lines: list[str] = [
        "<!-- GENERATED BY graph/build_theory.py from graph/theory_graph.json. Do not hand-edit. -->",
        "",
        "# Bipartite pair_exclusion Theory",
        "",
        "Readable companion compiled from [graph/theory_graph.json](../graph/theory_graph.json). "
        "Plain-English summary lives in [PAIR_EXCLUSION_OVERVIEW.md](../PAIR_EXCLUSION_OVERVIEW.md). Full Lean bindings, bug postmortem, "
        "and dependency graph live in [LEAN_VERIFICATION_AUDIT.md](LEAN_VERIFICATION_AUDIT.md).",
        "",
        f"- **Lean formalization:** [{lean_cfg['path']}/]({lean_path}/README.md) (`{lean_cfg['toolchain']}`, Mathlib `{lean_cfg['mathlib_rev']}`)",
        f"- **Pinned `cspgen` repo:** [`{code_repo['commit']}`]({code_repo['url']}/tree/{code_repo['commit']})",
        "- **Verify or regenerate:** `python3 pair-exclusion-theory/graph/build_theory.py --check` (or `--write`).",
        "",
        "## 1. Core Definitions",
        "",
    ]

    for nid in THEORY_SECTIONS["definitions"]:
        lines.extend(render_theory_entry(nodes_by_id[nid], lean_path))

    lines.extend(["## 2. Universal Lemmas and Small-Capacity Theorems", ""])
    for nid in THEORY_SECTIONS["universal"]:
        lines.extend(render_theory_entry(nodes_by_id[nid], lean_path))

    lines.extend(["## 3. Deadlock Theory and Csorba Small-Boat Characterization", ""])
    for nid in THEORY_SECTIONS["deadlock"]:
        lines.extend(render_theory_entry(nodes_by_id[nid], lean_path))

    ex = data["worked_example_tier1_fn"]
    core = ex["core_analysis"]
    vec_str = ", ".join(str(x) for x in ex["venn_8vector"])
    lines.extend([
        f"### Worked Example: {ex['title']}",
        "",
        ex["summary"],
        "",
        f"- **Hubs (tau = {ex['tau']}):** " + ", ".join(f"`{h}`" for h in ex["hubs"]),
        "- **Isolated nodes:** " + ", ".join(f"`{i}`" for i in ex["isolated"]),
        f"- **Total edges:** `{ex['edge_count']}`",
        f"- **8-vector `(k3, s12, s23, s13, p1, p2, p3, iso)`:** `({vec_str})` (`m_constr = {ex['m_constr']}`)",
        "",
        "```text",
    ])
    for h in ex["hubs"]:
        nbrs = ", ".join(ex["adjacency"][h])
        lines.append(f"{h:<3} -- {nbrs}")
    lines.extend([
        "```",
        "",
        f"Best 3-hub core: `k_shared = {core['k_shared']}` (`"
        + ", ".join(core["shared_nodes"])
        + f"`), `nu_private = {core['nu_private']}` (maximum matching over the {len(core['private_nodes'])} non-triple-shared satellites `"
        + ", ".join(core["private_nodes"])
        + f"`), score `{core['score']} < {core['tier1_threshold']}` (**Tier 1 does not fire**).",
        "",
        "| Hub pair | k_shared | Shared nodes | nu_private | Score | tau = 2 threshold |",
        "| --- | --- | --- | --- | --- | --- |",
    ])
    for row in ex["pair_analysis"]:
        pair_s = ", ".join(row["pair"])
        shared_s = ", ".join(row["shared_nodes"])
        lines.append(
            f"| `{{{pair_s}}}` | {row['k_shared']} | `{shared_s}` | {row['nu_private']} | {row['score']} | {row['tau2_threshold']} |"
        )
    lines.extend([
        "",
        f"**Tier 2 / Tier 3 outcome:** `min pair_score = {min(r['score'] for r in ex['pair_analysis'])}`, "
        f"`deg_min = {ex['deg_min']}`, `s_zeros = {ex['s_zeros']}` -> "
        f"**Tier 2 fires: `{ex['tier2_fires']}`**; **Tier 3 fires: `{ex['tier3_fires']}`**.",
        "",
        f"*Caveat:* {ex['caveat']} (See [LEAN_VERIFICATION_AUDIT.md](LEAN_VERIFICATION_AUDIT.md) for the `cspgen` test link.)",
        "",
        "## 4. The Slack Ladder Principle",
        "",
    ])
    for nid in THEORY_SECTIONS["slack_ladder"]:
        lines.extend(render_theory_entry(nodes_by_id[nid], lean_path))

    spec = data["slack_ladder_spec"]
    lines.extend([
        f"### Bounded search specification: `{spec['predicate']}`",
        "",
        f"- **Horizon:** {spec['horizon']}",
        f"- **Parity:** {spec['parity']}",
        f"- **State:** `{spec['state']}`, {spec['state_note']}",
        f"- **Initial state:** `{spec['initial_state']}`",
        "",
        "**Transition rules:**",
    ])
    for idx, step in enumerate(spec["steps"], start=1):
        lines.append(f"{idx}. {step}")
    lines.extend([
        "",
        f"- **Complexity:** {spec['complexity']}",
        "",
        "## 5. Classification Pipeline, Tables, and Complexity",
        "",
        "### Master Classification Pipeline",
        "",
        "```mermaid",
        "flowchart TD",
    ])
    pipe = data["classification_pipeline"]
    for pn in pipe["nodes"]:
        lbl = mermaid_label(pn["label"])
        if pn.get("shape") == "diamond":
            lines.append(f"    {pn['id']}{{{lbl}}}")
        else:
            lines.append(f"    {pn['id']}[{lbl}]")
    for pe in pipe["edges"]:
        if pe["label"]:
            lines.append(f"    {pe['source']} -->|{mermaid_label(pe['label'])}| {pe['target']}")
        else:
            lines.append(f"    {pe['source']} --> {pe['target']}")
    lines.extend([
        "```",
        "",
        "### Minimum Crossing Count (`L_min`) Classification (`n <= 9`, `C = max(1, tau)`)",
        "",
        "Rows marked `empirical_pre_ledger` summarize earlier pre-`study-folio` catalog observations not yet re-verified by `ledger.py`. For the `lowest passing k` rows, `k` denotes the smallest rung where `can_ordered_kcross_slack(k, C, kC - n)` from Section 4 returns True. `proved_by_hand` means a short written argument, not stated as a Lean theorem.",
        "",
        "| Condition | L_min | Status | Basis |",
        "| --- | --- | --- | --- |",
    ])
    for row in data["lmin_classification"]:
        lines.append(
            f"| {md_escape_cell(row['condition'])} | {md_escape_cell('`' + row['lmin'] + '`')} "
            f"| `{row['status']}` | {md_escape_cell(row['evidence'])} |"
        )

    lines.extend([
        "",
        "### Small-Capacity Invariants and Path Counts (`tau <= 1`, `C = 1`)",
        "",
        "| Family | Structure | L_min | N_paths | Status | Note |",
        "| --- | --- | --- | --- | --- | --- |",
    ])
    for row in data["tau_le1_invariants"]:
        lines.append(
            f"| {md_escape_cell(row['family'])} | {md_escape_cell('`' + row['structure'] + '`')} "
            f"| {md_escape_cell('`' + row['lmin'] + '`')} | {md_escape_cell('`' + row['n_paths'] + '`')} "
            f"| `{row['status']}` | {md_escape_cell(row['note'])} |"
        )

    lines.extend([
        "",
        "### Algorithmic Complexity Profile",
        "",
        "| Predicate | Computational model | Worst-case complexity | Note |",
        "| --- | --- | --- | --- |",
    ])
    for row in data["complexity_profile"]:
        lines.append(
            f"| {md_escape_cell('`' + row['predicate'] + '`')} | {md_escape_cell(row['model'])} "
            f"| {md_escape_cell('`' + row['complexity'] + '`')} | {md_escape_cell(row['note'])} |"
        )

    lines.extend([
        "",
        "## 6. Companion MacroDAG Calibration Soundness",
        "",
        "A **MacroDAG** composes multiple single-theory puzzle units in a directed acyclic graph via typed interlocks (defined in [TERMS.md](../../TERMS.md) and documented in `cspgen`'s [`docs/guides/macro_dag_guide.md`](https://github.com/cspgen/cspgen/blob/"
        + code_repo["commit"]
        + "/docs/guides/macro_dag_guide.md)).",
        "",
    ])
    for nid in THEORY_SECTIONS["macrodag"]:
        lines.extend(render_theory_entry(nodes_by_id[nid], lean_path))

    lines.extend(["## 7. Open Questions", ""])
    for n in data["nodes"]:
        if n["kind"] == "open_question":
            lines.append(f"- **{n['title']} (`{n['status']}`):** {n['summary']}")

    lines.extend(["", "## References", ""])
    for ref_key in sorted(data["references"].keys()):
        lines.append(f"- **`[{ref_key}]`** {data['references'][ref_key]['citation']}")

    lines.append("")
    return "\n".join(lines)


def render_audit_md(data: dict) -> str:
    lean_cfg = data["lean_project"]
    code_repo = data["code_repo"]
    nodes = data["nodes"]
    nodes_by_id = {n["id"]: n for n in nodes}
    edges = data["edges"]
    lean_path = f"../{lean_cfg['path']}"

    by_kind: dict[str, list[dict]] = defaultdict(list)
    for n in nodes:
        by_kind[n["kind"]].append(n)

    tactic_note = (
        ". It also checks that `Tier23Soundness.lean` has `0 by decide` proof tactics. "
        "(`Bool`-valued `decide (...)` appears there only in term expressions: definitions and matching `have` assertions.)"
        if lean_cfg.get("tier23_no_by_decide")
        else "."
    )

    lines: list[str] = [
        "<!-- GENERATED BY graph/build_theory.py from graph/theory_graph.json. Do not hand-edit. -->",
        "",
        f"# {data['title']}",
        "",
        "- **Source Graph IR:** [graph/theory_graph.json](../graph/theory_graph.json) (plain overview in [PAIR_EXCLUSION_OVERVIEW.md](../PAIR_EXCLUSION_OVERVIEW.md); readable proofs and formulas in [PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md](PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md))",
        f"- **Lean project:** [{lean_cfg['path']}/]({lean_path}/README.md) (`{lean_cfg['toolchain']}`, Mathlib `{lean_cfg['mathlib_rev']}`). The `.lean` sources are pinned by SHA-256 in the Graph IR.",
        f"- **Pinned `cspgen` repo:** [`{code_repo['commit']}`]({code_repo['url']}/tree/{code_repo['commit']})",
        f"- **Axiom check (run separately, after `lake build`):** [{lean_cfg['axiom_check_script']}](../{lean_cfg['axiom_check_script']}) fails unless every constant uses only "
        + ", ".join(f"`{a}`" for a in lean_cfg["allowed_axioms"])
        + ". `build_theory.py` statically checks `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, and trust-bypass keywords"
        + tactic_note,
        "- **What `--check` covers:** file hashes, cited Lean names, status rules, worked-example arithmetic, and export freshness. It does not run Lean or compare prose with theorem statements.",
        "- **Verify or regenerate:** `python3 pair-exclusion-theory/graph/build_theory.py --check` (or `--write`).",
        "",
        "## Core Definitions",
        "",
        "| Term | Plain-English meaning | Formula |",
        "| --- | --- | --- |",
    ]

    for n in by_kind["definition"]:
        formula = f"`{n['formula_ascii']}`" if n.get("formula_ascii") else "--"
        lines.append(
            f"| {md_escape_cell(n['title'] + fmt_refs(n))} | {md_escape_cell(n['summary'])} | {md_escape_cell(formula)} |"
        )

    lines.extend([
        "",
        "## Formalized Results",
        "",
        "Full statements, formulas, and reasoning live in [PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md](PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md).",
        "",
        "| Result | Status | Summary | Lean binding |",
        "| --- | --- | --- | --- |",
    ])

    for n in by_kind["theorem"]:
        short = n.get("short_summary") or n["summary"]
        lean_col = fmt_lean_binding(n, lean_path)
        lines.append(
            f"| {md_escape_cell(n['title'] + fmt_refs(n))} | `{n['status']}` | {md_escape_cell(short)} "
            f"| {md_escape_cell(lean_col)} |"
        )

    lines.extend([
        "",
        "## Hand-Proved Results (Not in Lean)",
        "",
        "| Result | Status | Summary |",
        "| --- | --- | --- |",
    ])
    for n in by_kind["hand_proof"]:
        short = n.get("short_summary") or n["summary"]
        lines.append(f"| {md_escape_cell(n['title'] + fmt_refs(n))} | `{n['status']}` | {md_escape_cell(short)} |")

    lines.extend([
        "",
        "## Bug-Finding Postmortem and Witnesses",
        "",
    ])

    for n in by_kind["bug_fix"]:
        lines.append(f"### {n['title']} (`{n['status']}`)")
        lines.append("")
        lines.append(n["summary"])
        lines.append("")
        witnesses = sorted(
            (nodes_by_id[e["source"]] for e in edges if e["target"] == n["id"] and e["rel"] == "witnesses"),
            key=lambda x: x["id"],
        )
        repairs = sorted(
            (nodes_by_id[e["source"]] for e in edges if e["target"] == n["id"] and e["rel"] == "repairs"),
            key=lambda x: x["id"],
        )
        if witnesses:
            lines.append("- **Witnesses:** " + "; ".join(
                f"{w['title']}: {fmt_lean_binding(w, lean_path, max_syms=BUG_SYMBOL_CAP, more_note='see Formalized Results')}"
                for w in witnesses
            ))
        if repairs:
            lines.append("- **Repaired by:** " + "; ".join(
                f"{r['title']} ({fmt_lean_binding(r, lean_path, max_syms=BUG_SYMBOL_CAP, more_note='see Formalized Results')})"
                for r in repairs
            ))
        lines.append("")

    bug_ids = {n["id"] for n in by_kind["bug_fix"]}
    bug_witnesses = {e["source"] for e in edges if e["rel"] == "witnesses" and e["target"] in bug_ids}
    lines.extend(["## Other Counterexamples", ""])
    for n in by_kind["counterexample"]:
        if n["id"] not in bug_witnesses:
            lines.append(f"- **{n['title']}:** {n['summary']} {fmt_lean_binding(n, lean_path)}")
    lines.append("")

    lines.extend([
        "## Implementation Bindings and Pre-Ledger Context",
        "",
        "Python implementations and pre-`study-folio` empirical notes are kept separate from Lean-proved theorems.",
        "",
        "| Item | Status | Summary | Binding |",
        "| --- | --- | --- | --- |",
    ])

    for n in by_kind["code_ref"]:
        lines.append(
            f"| {md_escape_cell(n['title'] + fmt_refs(n))} | `{n['status']}` | {md_escape_cell(n['summary'])} "
            f"| {md_escape_cell(fmt_code_binding(n, code_repo))} |"
        )
    for n in by_kind["empirical_note"]:
        lines.append(
            f"| {md_escape_cell(n['title'] + fmt_refs(n))} | `{n['status']}` | {md_escape_cell(n['summary'])} | -- |"
        )

    lines.extend([
        "",
        "## Open Questions and Deferred Items",
        "",
    ])
    for n in by_kind["open_question"]:
        lines.append(f"- **{n['title']} (`{n['status']}`):** {n['summary']}")

    lines.extend([
        "",
        "## Dependency Graph",
        "",
        "Unlabeled arrows (`A --> B`) denote `depends_on` (dependent -> dependency). Other relations are labeled.",
        "",
        "```mermaid",
        "flowchart TB",
    ])

    subgraphs = [
        ("sg_defs", "Definitions", ["definition"]),
        ("sg_thms", "Formalized Results", ["theorem"]),
        ("sg_hand", "Hand Proofs", ["hand_proof"]),
        ("sg_bugs", "Bugs and Witnesses", ["bug_fix", "counterexample"]),
        ("sg_ctx", "Code and Pre-Ledger Context", ["code_ref", "empirical_note"]),
        ("sg_oq", "Open Questions", ["open_question"]),
    ]
    for sg_id, sg_title, kinds in subgraphs:
        sg_nodes = sorted((n for n in nodes if n["kind"] in kinds), key=lambda x: x["id"])
        if not sg_nodes:
            continue
        lines.append(f'    subgraph {sg_id}["{sg_title}"]')
        for n in sg_nodes:
            lines.append(f"        {mermaid_id(n['id'])}[{mermaid_label(n['title'])}]")
        lines.append("    end")

    for e in sorted(edges, key=lambda x: (x["source"], x["target"], x["rel"])):
        src_id = mermaid_id(e["source"])
        dst_id = mermaid_id(e["target"])
        if e["rel"] == "depends_on":
            lines.append(f"    {src_id} --> {dst_id}")
        else:
            lines.append(f"    {src_id} -->|{e['rel']}| {dst_id}")

    lines.extend([
        "```",
        "",
        "## Lean Module Inventory",
        "",
        "| Module | Namespace | Role |",
        "| --- | --- | --- |",
    ])

    for mod in data["modules"]:
        mfile = mod["file"]
        lines.append(
            f"| [`{mfile}`]({lean_path}/{mfile}) | `{mod['namespace']}` | {md_escape_cell(mod['role'])} |"
        )

    lines.extend([
        "",
        "## References",
        "",
    ])
    for ref_key in sorted(data["references"].keys()):
        lines.append(f"- **`[{ref_key}]`** {data['references'][ref_key]['citation']}")

    lines.append("")
    return "\n".join(lines)


def render_html(data: dict) -> str:
    payload = json.dumps(data, sort_keys=True, ensure_ascii=True)
    payload_safe = payload.replace("</", "<\\/")
    title_esc = html.escape(data["title"])
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title_esc}</title>
<style>
  body {{ font-family: system-ui, -apple-system, sans-serif; margin: 0; color: #1f2328; background: #f6f8fa; }}
  header {{ background: #ffffff; border-bottom: 1px solid #d0d7de; padding: 14px 20px; }}
  header h1 {{ margin: 0 0 6px; font-size: 18px; }}
  .controls {{ display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }}
  input, select {{ padding: 6px 8px; border: 1px solid #d0d7de; border-radius: 6px; font-size: 13px; }}
  main {{ display: grid; grid-template-columns: 340px 1fr; gap: 16px; padding: 16px 20px; }}
  .list, .detail {{ background: #ffffff; border: 1px solid #d0d7de; border-radius: 8px; padding: 12px; }}
  .list {{ max-height: 75vh; overflow: auto; }}
  .item {{ padding: 8px 10px; border-radius: 6px; cursor: pointer; border-bottom: 1px solid #eaeef2; }}
  .item:hover, .item.active {{ background: #ddf4ff; }}
  .badge {{ display: inline-block; font-size: 11px; padding: 1px 6px; border-radius: 10px; background: #eaeef2; margin-left: 4px; }}
  .formula {{ font-family: ui-monospace, SFMono-Regular, monospace; background: #f6f8fa; padding: 8px 10px; border-left: 3px solid #0969da; margin: 10px 0; }}
  .edge-btn {{ display: inline-block; margin: 2px 4px 2px 0; padding: 3px 8px; font-size: 12px; border: 1px solid #d0d7de; border-radius: 6px; background: #f6f8fa; cursor: pointer; }}
  .edge-btn:hover {{ background: #ddf4ff; }}
  @media (max-width: 820px) {{ main {{ grid-template-columns: 1fr; }} }}
</style>
</head>
<body>
<header>
  <h1>{title_esc}</h1>
  <div class="controls">
    <input id="q" type="search" placeholder="Search title, summary, or Lean symbol...">
    <select id="kind"><option value="">All kinds</option></select>
    <select id="status"><option value="">All statuses</option></select>
  </div>
</header>
<main>
  <div class="list" id="list"></div>
  <div class="detail" id="detail"><p>Select a node to inspect its summary, formula, reasoning, bindings, and edges.</p></div>
</main>
<script>
const G = {payload_safe};
const byId = Object.fromEntries(G.nodes.map(n => [n.id, n]));
const qEl = document.getElementById("q");
const kEl = document.getElementById("kind");
const sEl = document.getElementById("status");
const listEl = document.getElementById("list");
const detailEl = document.getElementById("detail");
let activeId = G.nodes.length ? G.nodes[0].id : null;

for (const k of G.ontology.node_kinds) {{
  const o = document.createElement("option"); o.value = k; o.textContent = k; kEl.appendChild(o);
}}
for (const s of G.ontology.statuses) {{
  const o = document.createElement("option"); o.value = s; o.textContent = s; sEl.appendChild(o);
}}

function esc(str) {{
  return String(str).replace(/[&<>"']/g, c => ({{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}}[c]));
}}

function renderDetail(id) {{
  const n = byId[id];
  if (!n) return;
  activeId = id;
  let h = `<h2>${{esc(n.title)}}</h2>`;
  h += `<p><span class="badge">${{esc(n.kind)}}</span><span class="badge">${{esc(n.status)}}</span> <code>${{esc(n.id)}}</code></p>`;
  h += `<p>${{esc(n.summary)}}</p>`;
  if (n.formula_ascii) h += `<div class="formula">${{esc(n.formula_ascii)}}</div>`;
  if (Array.isArray(n.reasoning) && n.reasoning.length) {{
    h += `<h3>Reasoning</h3><ol>` + n.reasoning.map(step => `<li>${{esc(step)}}</li>`).join("") + `</ol>`;
  }}
  if (n.lean) {{
    const syms = Array.isArray(n.lean.symbols) ? n.lean.symbols : [];
    h += `<p><strong>Lean:</strong> <code>${{esc(n.lean.module)}}</code> (namespace <code>${{esc(n.lean.namespace)}}</code>): `;
    h += syms.map(s => `<code>${{esc(s)}}</code>`).join(", ") + `</p>`;
  }}
  if (n.code) {{
    const url = G.code_repo.url + "/blob/" + G.code_repo.commit + "/" + n.code.path;
    h += `<p><strong>Code:</strong> <a href="${{esc(url)}}" target="_blank" rel="noopener"><code>${{esc(n.code.path)}}</code></a>`;
    if (Array.isArray(n.code.symbols) && n.code.symbols.length) h += `: ` + n.code.symbols.map(s => `<code>${{esc(s)}}</code>`).join(", ");
    h += `</p>`;
  }}
  if (Array.isArray(n.refs) && n.refs.length) {{
    h += `<p><strong>References:</strong> ` + n.refs.map(r => `[${{esc(r)}}] ${{esc((G.references[r] || {{}}).citation || "")}}`).join("; ") + `</p>`;
  }}
  const out = G.edges.filter(e => e.source === id);
  const inc = G.edges.filter(e => e.target === id);
  if (out.length) {{
    h += `<h3>Outgoing</h3>` + out.map(e => `<button class="edge-btn" data-id="${{esc(e.target)}}">${{esc(e.rel)}} -&gt; ${{esc(byId[e.target].title)}}</button>`).join("");
  }}
  if (inc.length) {{
    h += `<h3>Incoming</h3>` + inc.map(e => `<button class="edge-btn" data-id="${{esc(e.source)}}">${{esc(byId[e.source].title)}} --${{esc(e.rel)}}--&gt;</button>`).join("");
  }}
  detailEl.innerHTML = h;
  for (const btn of detailEl.querySelectorAll(".edge-btn")) {{
    btn.addEventListener("click", () => {{ renderDetail(btn.dataset.id); renderList(); }});
  }}
}}

function renderList() {{
  const q = qEl.value.toLowerCase();
  const k = kEl.value;
  const s = sEl.value;
  const items = G.nodes.filter(n => {{
    if (k && n.kind !== k) return false;
    if (s && n.status !== s) return false;
    if (!q) return true;
    const syms = n.lean && Array.isArray(n.lean.symbols) ? n.lean.symbols : [];
    const hay = [n.id, n.title, n.summary, n.formula_ascii || "", ...(n.reasoning || []), ...syms].join(" ").toLowerCase();
    return hay.includes(q);
  }});
  listEl.innerHTML = items.map(n => `<div class="item ${{n.id === activeId ? "active" : ""}}" data-id="${{esc(n.id)}}"><strong>${{esc(n.title)}}</strong><div><span class="badge">${{esc(n.kind)}}</span><span class="badge">${{esc(n.status)}}</span></div></div>`).join("");
  for (const el of listEl.querySelectorAll(".item")) {{
    el.addEventListener("click", () => {{ renderDetail(el.dataset.id); renderList(); }});
  }}
}}

qEl.addEventListener("input", renderList);
kEl.addEventListener("change", renderList);
sEl.addEventListener("change", renderList);
renderList();
if (activeId) renderDetail(activeId);
</script>
</body>
</html>
"""


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify graph/theory_graph.json and export read-only views to docs/.")
    parser.add_argument(
        "--dir",
        default=str(Path(__file__).resolve().parent.parent),
        help="Theory root directory containing graph/, docs/, and lean/.",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="Write generated docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md and docs/LEAN_VERIFICATION_AUDIT.md.")
    mode.add_argument("--check", action="store_true", help="Verify Graph IR, Lean bindings, ASCII, docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md, and docs/LEAN_VERIFICATION_AUDIT.md.")
    parser.add_argument("--html", default=None, help="Optional output path for self-contained offline HTML viewer.")
    args = parser.parse_args()

    study_dir = Path(args.dir).resolve()
    ir_path = study_dir / "graph" / "theory_graph.json"
    docs_dir = study_dir / "docs"
    out_theory = docs_dir / "PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md"
    out_audit = docs_dir / "LEAN_VERIFICATION_AUDIT.md"

    if not ir_path.exists():
        print(f"ERROR: missing {ir_path}", file=sys.stderr)
        return 1

    data = json.loads(ir_path.read_text(encoding="utf-8"))
    errors = verify_graph(study_dir, data)

    for fname in ("graph/theory_graph.json", "graph/build_theory.py", "graph/check_axioms.lean", "PAIR_EXCLUSION_OVERVIEW.md", "lean/PairExclusion/README.md"):
        check_ascii_file(study_dir / fname, errors)
    for fname in ("PAIR_EXCLUSION_OVERVIEW.md", "lean/PairExclusion/README.md"):
        p = study_dir / fname
        if p.exists():
            check_gfm_tables(p.read_text(encoding="utf-8"), fname, errors)

    rendered_theory = render_theory_md(data)
    rendered_audit = render_audit_md(data)
    for label, rendered in (("docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md", rendered_theory), ("docs/LEAN_VERIFICATION_AUDIT.md", rendered_audit)):
        bad_idx = [i for i, ch in enumerate(rendered) if ord(ch) >= 128]
        if bad_idx:
            errors.append(f"rendered {label} contains non-ASCII character at index {bad_idx[0]}")
        check_gfm_tables(rendered, label, errors)

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    do_write = args.write or (not args.check and args.html is None)
    if do_write:
        docs_dir.mkdir(parents=True, exist_ok=True)
        out_theory.write_text(rendered_theory, encoding="ascii")
        out_audit.write_text(rendered_audit, encoding="ascii")
        print(f"WROTE: docs/{out_theory.name}, docs/{out_audit.name}")

    if args.check:
        stale = []
        for out_path, rendered in ((out_theory, rendered_theory), (out_audit, rendered_audit)):
            if not out_path.exists():
                stale.append(f"docs/{out_path.name} missing")
            elif out_path.read_bytes() != rendered.encode("ascii"):
                stale.append(f"docs/{out_path.name} out of date")
        if stale:
            for item in stale:
                print(f"ERROR: {item}; run graph/build_theory.py --write", file=sys.stderr)
            return 1
        print("CHECK_PASS: graph/theory_graph.json, Lean bindings, 7-bit ASCII, docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md, and docs/LEAN_VERIFICATION_AUDIT.md are in sync")

    if args.html:
        html_path = Path(args.html)
        html_path.parent.mkdir(parents=True, exist_ok=True)
        html_out = render_html(data)
        html_path.write_text(html_out, encoding="ascii")
        print(f"WROTE_HTML: {html_path}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
