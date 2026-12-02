[![make.fun competition](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/AdnanBoot/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/AdnanBoot/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver (`nonogram-solver-01-run-20261202`)

Deterministic Nonogram solver in plain JavaScript (`main.ts`, Node 22+ type-stripping, `node:*` builtins only).

## Design

- **Exact Line Solver & Propagation:** Forward/backward dynamic programming over clue blocks computes exact placement counts and all forced filled/empty cells in $O(k \cdot L)$ time, propagated to a fixed point across rows and columns.
- **Line-Placement DFS:** Branches on the unsolved line with the fewest consistent placements ($> 1$), enumerating placements via backward-DP-pruned search (zero dead ends) with bounded cell probing when branching factors are high.
- **Belief Propagation Guidance:** For large under-constrained grids (e.g., $60\times 70$ puzzles), sum-product belief propagation in log-space computes cell marginals to order line placements and drive deterministic decimation before finishing with exact line-placement DFS.
- **Strict Determinism:** No clock reads, no `Math.random`, and fixed ASCII sorting; work is bounded strictly by deterministic operation counters scaled by puzzle area.

## Practice Score

- **1,000,000 / 1,000,000** (10/10 instances solved, ~7.7s total on practice set).
