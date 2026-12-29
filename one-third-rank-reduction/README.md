# Subcubic rank reduction to one third in synchronizing automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · Revised 29 December 2026

[PDF · 11 pages](paper/one-third-rank-reduction.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/996226f161bae89beae6a29c50c3780393bb4388/one-third-rank-reduction/code) · [Verification log](verification/lean.log) · [First version](https://doi.org/10.5281/zenodo.25666813)

A synchronizing automaton can reach rank ⌊n/3⌋ at cost o(n³) for large n. For every attainable target r, including in nonsynchronizing automata, the revised paper bounds the remaining cost by a binomial difference and the full cost by (19/162)(n−r)³ + o(n³). The error is uniform on the n³ scale. [Wang and Dong](https://arxiv.org/abs/2612.32328v2) give a stronger coefficient for synchronization.

Section 9 completes the partial reduction using the Frankl–Pin inequality. [FinalStretch.lean](code/FinalStretch.lean) verifies the exact suffix cost, the general coefficient and the connected case. The component summation in Corollary 5 is proved in the paper. The estimate for a full reset is still cubic.

[ThirdAll157.lean](code/ThirdAll157.lean) contains the synchronizing and general attainable-target theorems. [ThirdReach157.lean](code/ThirdReach157.lean) treats strongly connected actions. The [finite gap estimate](code/Fibres157.lean) and [support estimate](code/PairSupport157.lean) drive the argument. The formal derivation of the rank theorem uses the 2n case and auxiliary lemmas in this project. Sections 4 and 5 give the corresponding paper argument for arbitrary fixed linear budgets.

## Reproducibility

The [proof project](code/) contains 242 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and formalization and generated most of the text. The author reviewed the original manuscript and its proofs. No human review is claimed for the additions or for the Lean code. Original files are distributed under [CC BY 4.0](LICENSE).
