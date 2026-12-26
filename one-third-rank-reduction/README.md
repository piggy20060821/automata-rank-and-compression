# Subcubic rank reduction to one third in synchronizing automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 27 December 2026 · Preprint v1.0.0

[PDF · 9 pages](paper/one-third-rank-reduction.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/ae93f7ad5fc3e395c9e1e20075a3290dd02c681a/one-third-rank-reduction/code) · [Verification log](verification/lean.log)

Every sufficiently large synchronizing automaton admits a word of rank at most ⌊n/3⌋ and length o(n³), uniformly over the alphabet. This controls an intermediate rank, not the cost of a full reset.

[ThirdAll157.lean](code/ThirdAll157.lean) contains the synchronizing and general attainable-target theorems. [ThirdReach157.lean](code/ThirdReach157.lean) treats strongly connected actions. The [finite gap estimate](code/Fibres157.lean) and [support estimate](code/PairSupport157.lean) drive the argument. The formal derivation of the rank theorem uses the 2n case and auxiliary lemmas in this project. Sections 4 and 5 give the corresponding paper argument for arbitrary fixed linear budgets.

## Reproducibility

The [proof project](code/) includes all 241 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and formalization and generated most of the text. The author reviewed the manuscript and its proofs. The Lean code was machine-checked and has not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
