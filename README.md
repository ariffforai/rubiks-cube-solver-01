[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/ariffforai/rubiks-cube-solver-01/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/ariffforai/rubiks-cube-solver-01/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

# Two-phase Rubik's Cube solver

A Kociemba two-phase solver for the [make.fun rubiks-cube-solver-01 bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129): one program answers 10 scrambled 3×3×3 cubes per set, as short as it can in the half-turn metric.

`main.ts` is the whole solver (Node 22, standard library only, deterministic). Phase 1 orients all corners and edges and puts the middle-slice edges in place; phase 2 solves inside `<U,D,R2,L2,F2,B2>`. Pruning tables are generated at runtime by BFS, so the repo ships no tables. The search is budgeted by work (a fixed node budget per cube), never by the clock, so two runs write byte-identical answers.

Practice score (kit grader, practice set): **645,160** — all 10 instances answered, solutions of 18–21 moves (par 14–16). House baseline two-phase 1.0.0 scores 564,967 on the same set.

## Run

`node main.ts` with `/input/<id>/cube.txt` present; it writes `/output/<id>/solution.txt` for each instance. `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths for local runs.

## License

MIT — see LICENSE.
