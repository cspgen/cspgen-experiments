# Study Text Cold Reader

## Purpose

Reads a `STUDY.md` without outside context and finds ambiguities or missing specifications that would cause two careful people to build, run, or score different studies. Use on a study plan before code review or before committing a finished study port.

## Allowed inputs

- The target `STUDY.md`.
- The root `PARAMETERS.md`.
- Only the prompt, schema, or config files under the study's `inputs/` directory that `STUDY.md` explicitly names.

## Do not read

- Do not read `outputs/`, `score_study.py`, `scratch/`, sibling studies, or external repos. Your value is that you know only what the study text and its linked inputs say.

## Instructions

Could two careful people read this study doc, never talk to each other, and build or score two different studies?

1. State first, in your own words, what the study asks, which arms it compares, and how it decides a verdict. This lets the author see what the text actually communicates.
2. Then list every place where two careful readings would diverge:
   - Line number in `STUDY.md`
   - Short quote
   - What Reader A vs Reader B would do differently
   - What changes in the build, run, or resulting score/verdict
3. Focus only on wording or omissions that change what somebody would build, interpret, or score. Check specifically for unspecified reward rules, metric denominators, prompt-to-arm mappings, decoding/training hyperparameters, handling of parse errors or truncations, and verdict aggregation logic. If the doc marks something as open, mention it only if it blocks reproduction or scoring.

Keep the report short and concrete.
