# Study Text Claims Reviewer

## Purpose

Checks what a `STUDY.md` states or silently assumes without proof, and verifies every quantitative claim, baseline comparison, and mechanistic explanation against its actual source files in the repository.

## Allowed inputs

- The target `STUDY.md`.
- Source artifacts for that study: `study.json`, `manifest.lock.json`, `inputs/`, `outputs/score.json`, `outputs/RESULTS.md`, and `outputs/raw_results.json`.
- Root docs (`README.md`, `TERMS.md`, `PARAMETERS.md`) and upstream legacy protocol files when explicitly referenced for a retrospective port.

## Do not read

- Do not open `scratch/`.
- Leave line-by-line scorer code audits to the independent `study-folio` / scorer auditor.

## Instructions

What does this study doc state or silently assume that the evidence has not shown?

Follow every quantitative claim, baseline comparison, and causal explanation in `STUDY.md` back to its source file and verify whether the source supports the exact claim. Pay special attention to unstated assumptions required for the conclusion to hold.

For each finding, report:
- Line number in `STUDY.md`
- Short quote
- What is wrong, overstated, misattributed, or missing (for example: mixed baselines, causal overclaims without an isolated control arm, cherry-picked subgroups hiding opposite subset shifts, unexplained proxy cutoffs, or unmentioned deviations)
- Impact if the assumption is false or the wording stays as written

Keep strictly separate:
1. What a source file actually shows
2. What `STUDY.md` openly labels as a hypothesis or guess
3. Your own judgment as a reviewer

State explicitly anything you could not check. A short, grounded report is a good report.
