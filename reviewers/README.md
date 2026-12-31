# Study review prompts

Tool- and vendor-agnostic review prompts for checking a study before committing or merging it. Run them alongside `study-folio`'s `ledger.py verify --check` and an independent audit of `score_study.py`, `manifest.lock.json`, and `outputs/raw_results.json`.

| Prompt | What it checks | Input scope |
| --- | --- | --- |
| [plain-words-reader.md](plain-words-reader.md) | Whether somebody who was not there can understand `"In plain words"` on first reading | Pasted text only (no file access) |
| [study-text-cold-reader.md](study-text-cold-reader.md) | Whether two careful people reading the study doc alone would build and score the same study | Target `STUDY.md`, root `PARAMETERS.md`, and named files under `inputs/` |
| [study-text-claims-reviewer.md](study-text-claims-reviewer.md) | Whether every number, baseline comparison, and causal claim matches its source files and avoids hidden assumptions | Target `STUDY.md` plus `outputs/score.json`, `outputs/RESULTS.md`, `outputs/raw_results.json`, `study.json`, `manifest.lock.json`, and `inputs/` |
| [study-text-design-reviewer.md](study-text-design-reviewer.md) | Whether the design answers its stated question, aligns arms/gates/verdicts, and keeps conclusions within what was tested | Target `STUDY.md`, root `AGENTS.md`, root `README.md`, and root `PARAMETERS.md` (plus `study.json` and `outputs/score.json` when verifying gates) |

## How to run

- Give each prompt to a fresh context (a subagent, a separate chat session, or a human reviewer) so the reviewer does not inherit the author's assumptions.
- No vendor-specific config, frontmatter, or harness is required. Paste the prompt text together with the target input. For `plain-words-reader.md`, paste only the `"In plain words"` paragraph. For the other three, pass the path to `STUDY.md`.
- Address actionable findings before committing the study. If `study.json` or `score_study.py` changes, re-run `ledger.py freeze --force` (pre-commit) and `ledger.py verify --check`.
