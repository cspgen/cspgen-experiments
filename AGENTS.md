# Working on cspgen experiments

These are defaults, not a checklist. If one does not fit a specific study, do something better and say why.

## Ask a question that matters

- State up front what changes for each verdict (`PASS`, `PARTIAL`, `FALSIFIED`, `INCONCLUSIVE`). If nothing changes, pick another question.
- Pick the parameters that matter for the question from [PARAMETERS.md](PARAMETERS.md), and list them in `study.json["parameters"]`.
- Run cheap Gate #0 viability and length checks and read raw outputs before spending GPU or API budget.
- If every arm scores near 0% or 100%, change the task or base model instead of scaling sample size.
- Write down surprises even when they do not match the hypothesis. They are often the next study.

## Write for somebody who was not there

- Every `STUDY.md` starts with "In plain words": the question, the result, and what to do next. Keep it concise. There is no word limit.
- Put only these in `STUDY.md`: the question, high-level setup, one small headline result table, what went wrong, and what changes next. Do not dump numbers in parentheses or copy tables.
- Exact hyperparameters, commits, and pass marks live in `study.json`. Full metric tables, per-slice breakdowns, and hashes live in machine-generated `outputs/RESULTS.md` and `outputs/score.json`.
- State up front in `STUDY.md` that `study.json` and `outputs/RESULTS.md` win if prose and machine files differ.
- Use common words where possible. Define domain terms once in [TERMS.md](TERMS.md) or at first use.
- Before committing a study, run the tool-agnostic review prompts in [reviewers/README.md](reviewers/README.md) alongside `ledger.py verify --check`.

## Follow study-folio and let git prove order

- Never hand-edit machine-generated outputs. Only `ledger.py` (from `study-folio`) writes `outputs/score.json`, `outputs/RESULTS.md`, `manifest.lock.json`, `TOPICS_INDEX.md`, and `LINEAGE.md`.
- Run `ledger.py freeze` before you generate results. If `study.json`, `score_study.py`, `run_study.py`, or local helper `*.py` files change after freezing, record the reason in `study.json["deviations"]` so it renders under `Protocol Deviations`.
- Keep `score_study.py` pure stdlib and deterministic. Resolve all paths relative to `--study-dir`, sort dict keys and sets, and use `json.dumps(..., sort_keys=True)`. Every `PYTHONHASHSEED` must produce identical output inside isolated `/tmp` verification runs.
- Keep negative results canonical. Leave `FAIL` and `FALSIFIED` studies in their canonical study directories. Use gitignored `scratch/` for prototypes, drafts, and unverified exploration.
- Do not vendor `cspgen` source code. Pin the `cspgen` release or commit SHA in `study.json` instead of copying code from the main repository.

## Training, evaluation, and publishing hygiene

- Use matched SAT/UNSAT twins: pair each solvable puzzle with a threshold-minimal impossible one, and grade both with proof checking (`--require-unsat-cert`).
- Pin exact base model IDs, decoding parameters, context/token limits, and prompt templates.
- Evaluate **merged `bf16` weights** for final RLVR checkpoints. Do not rely solely on `vLLM` LoRA hot-swap, which undercounted witness-schema failures in study `04`.
- Never commit API keys, tokens, hardcoded local or container filesystem paths, `.lake/` caches, or multi-GB model weights to git.
- Store large checkpoints and raw RLVR `rollouts.ndjson` trajectories on public, read-only HuggingFace repositories clearly marked as diagnostic archives. Keep git itself 100% self-contained with frozen eval inputs and per-item `outputs/raw_results.json` so `ledger.py verify` passes offline.
