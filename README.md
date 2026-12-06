# Rubik's Cube Solver

[![make.fun bounty](https://img.shields.io/badge/make.fun-bounty-blue)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Node 22](https://img.shields.io/badge/node-22-green)](https://nodejs.org/)

A two-phase (Kociemba) solver for make.fun's **"Build the best Rubik's Cube solver, 6 December 2026"** bounty (`rubiks-cube-solver-01-run-20261206`, $150 in USDC), written from scratch in a single `main.ts` (Node 22, no dependencies).

## Approach

- The 54-letter facelet string is parsed into a cubie cube (corners/edges, permutation and orientation), using the move definitions of the kit's `cube.mjs`.
- Phase 1 searches (iterative deepening) into the subgroup `<U, D, R2, F2, L2, B2>` on the twist / flip / slice-position coordinates; every phase-1 solution is completed by an IDA* phase-2 search on the URFtoDLF / URtoDF arrangement coordinates plus slice permutation and corner parity, keeping the shortest total solution.
- All move tables and BFS pruning tables are generated at start-up from the cubie move definitions — nothing is shipped as data, so the entry stays small.
- The search runs on six views of the cube — itself, its inverse, and two whole-cube rotations that bring another axis to the U/D axis, each with and without inversion (rotations computed at run time from the 3D geometry of the facelet net) — and keeps the shortest solution found across views.
- Budgets are node counts (12M search nodes per view), never the clock: two runs on the same input write byte-identical output files.

## Local results (practice set)

Practice set score **711,462** vs the house baseline two-phase 1.0.0's **585,405** (+21.6%), average **18.9 moves** per cube, 10/10 solved, wall time ~28 s (limit 60 s), two runs byte-identical.
