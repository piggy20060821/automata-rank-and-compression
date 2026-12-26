# A subquadratic bound for merging a prescribed state in synchronizing automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 27 December 2026 · Preprint v1.0.0

[PDF · 6 pages](paper/prescribed-state-merging.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/fc78f4130368324a3e8f93fbf180598fd94f9887/prescribed-state-merging/code) · [Verification log](verification/lean.log)

In any strongly connected synchronizing automaton on n states, a prescribed state can be merged with some other initial state in o(n²) letters. The partner can even be required to belong to a specified image of rank at least two obtained at linear cost. The result improves [the earlier one-quarter estimate](https://doi.org/10.5281/zenodo.25242883). It leaves the linear bound open.

[Local156.lean](code/Local156.lean) contains the local expansion theorem. [Partner156.lean](code/Partner156.lean) proves the prescribed-state, image and extension statements. The finite obstruction is proved in [Obstruction156.lean](code/Obstruction156.lean). The asymptotic notation in the text summarizes explicit finite quantifiers.

## Reproducibility

The [proof project](code/) includes all 201 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and formalization and generated most of the text. The author reviewed the manuscript and its proofs. The Lean code was machine-checked and has not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
