# Polynomially superlinear state avoidance in binary synchronizing automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 27 December 2026 · Preprint v1.0.0

[PDF · 7 pages](paper/binary-state-avoidance.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/f41b4cf81601747ac1ff0326907b7c74c4c24688/binary-state-avoidance/code) · [Verification log](verification/lean.log)

For each fixed ε > 0 and every sufficiently large n, a strongly connected synchronizing binary automaton has at least (1 − ε)n states that each require Ωε(n^(3/2)/√log n) letters to avoid. Every pair merges in at most 3n/2 letters. The construction extends [Nazeeh Abdul-Hadi's earlier superlinear examples](https://hexagonmath.org/2612.08258v1).

[Density166.lean](code/Density166.lean) proves Theorem 1. [TargetSize.lean](code/TargetSize.lean) gives the finite estimate for omitting one of exactly p targets. [TypicalSets.lean](code/TypicalSets.lean) counts the exceptional sets for simultaneous avoidance of all k targets. Asymptotic comparisons are made in the paper. This gives lower bounds for selected automata, distinct from the [general avoidance upper bound](https://doi.org/10.5281/zenodo.25337336).

For independent finite tests run `python3 -B verification/audit.py` and compare its output with [audit.log](verification/audit.log). These tests cover 103 parameter cases. The general results follow from the proofs.

## Reproducibility

The [proof project](code/) includes all 30 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and formalization and generated most of the text. The author reviewed the manuscript and its proofs. The Lean code was machine-checked and has not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
