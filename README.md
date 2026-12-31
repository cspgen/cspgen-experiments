# cspgen experiments

Experiments and proofs behind [cspgen](https://github.com/cspgen/cspgen), a generator of logic puzzles for training and testing language models. Each puzzle comes as a matched pair, one solvable and one impossible, and every answer can be checked by a program. The puzzle catalogs live in [cspgen-datasets](https://github.com/cspgen/cspgen-datasets).

## What we know so far

- **Reinforcement learning on these puzzles has not improved a small model.** Every run on `Qwen3-4B-Instruct-2507` missed its target. Fixing the prompts and answer formats helped the untrained model more than any training run did. Training a stronger model is untested.
- **Impossible river-crossing puzzles can be detected exactly and quickly.** This covers puzzles whose forbidden pairs run only between two groups, with the smallest boat that could possibly work. The theorem behind the test is proved in Lean 4. The Python code that applies it is checked against puzzle catalogs, not proved.
- **We do not yet know how public models score on the full puzzle suite.** That evaluation is planned.

Unsolved problems and abandoned ideas are in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md).

## Reinforcement learning studies

Each study in [rlvr/](rlvr/TOPIC.md) follows up on what went wrong in the one before. All of them ended `FALSIFIED`: the study ran properly and missed its pass mark.

| Study | What we tried | What happened |
|---|---|---|
| [01](rlvr/01-qwen3-4b-l2-hallucination-rescue/STUDY.md) | Partial credit for saying "impossible" without a valid proof | The model learned to give up on solvable puzzles |
| [02](rlvr/02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md) | Fine-tuning on solved puzzles first | The model got much worse, so reinforcement learning never ran |
| [03](rlvr/03-qwen3-4b-5theory-binary-grpo/STUDY.md) | Strict pass-or-fail rewards | Accuracy fell, partly because answers drifted into the wrong JSON format |
| [04](rlvr/04-qwen3-4b-evalmatched-existence-proof/STUDY.md) | Training puzzles matched in size to the test | Little change overall, and the format problem remained |
| [05](rlvr/05-qwen3-4b-3theory-clean-schema/STUDY.md) | Clearer format instructions, focused on one puzzle type | The format problem went away, but accuracy did not improve and the model barely changed in training |

All of them fixed their plans before training. Study 04 also has a lock file from before it ran. The others got theirs when we moved them into this repo, as each one notes.

## River-crossing theory

[pair-exclusion-theory/](pair-exclusion-theory/PAIR_EXCLUSION_OVERVIEW.md) asks how small a boat can be when some items cannot be left together. Start with the overview. From there:

- [Theorems and proofs](pair-exclusion-theory/docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md) gives the mathematics in readable form.
- [Lean verification audit](pair-exclusion-theory/docs/LEAN_VERIFICATION_AUDIT.md) shows which claims are proved in Lean, which are not, and the mistakes we found.
- [Lean source](pair-exclusion-theory/lean/PairExclusion/README.md) describes each proof file.

You can check the proofs on your own computer. You need elan (the Lean version manager) and about 10 GB of disk space. Follow the [setup steps](pair-exclusion-theory/lean/PairExclusion/README.md#build-and-verify). We have not yet tested them from a clean clone.

## Planned

- A speed comparison of the exact river-crossing test against the older rules it replaced.
- An evaluation of public models on the full puzzle suite, requiring a proof for every "impossible" answer.
- Reinforcement learning on a stronger or reasoning-focused model.

## Reading and adding studies

Every `STUDY.md` opens with a short plain-language summary. Exact settings are in `study.json` and full results in `outputs/RESULTS.md`. Finished studies stay as they are, including failed ones.

- [TERMS.md](TERMS.md) defines the words used across studies.
- [AGENTS.md](AGENTS.md) has the rules for running a new study.
- [PARAMETERS.md](PARAMETERS.md) lists the settings a study can vary.
- [reviewers/](reviewers/README.md) has the review prompts to run before committing.

## License

MIT. See [LICENSE](LICENSE).
