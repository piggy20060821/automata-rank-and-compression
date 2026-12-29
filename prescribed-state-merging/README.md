# A subquadratic bound for merging a prescribed state in synchronizing automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · Revised 29 December 2026

[PDF · 10 pages](paper/prescribed-state-merging.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/996226f161bae89beae6a29c50c3780393bb4388/prescribed-state-merging/code) · [Verification log](verification/lean.log) · [First version](https://doi.org/10.5281/zenodo.25666512)

A prescribed state merges with a partner from any specified image of rank at least two reached in O(n) steps, in total time o(n²). For an unrestricted partner the finite bound now reads 4μ ≤ n² + (6j² + 8j + 6)n, with j the ceiling of the cube root of n. The earlier correction was (10j² + 12j)n. [Douglas and Mghirbi, Theorem B](https://doi.org/10.5281/zenodo.25461657) refute the linear conjecture with a binary family requiring Ω(n^(3/2)) letters.

The original version incorrectly described the linear bound as open. The correction leaves the upper bound intact. Section 7 incorporates the [earlier covering method](https://doi.org/10.5281/zenodo.25242883). [CoupledCover.lean](code/CoupledCover.lean#L116) checks the improved finite estimate. [examples.py](verification/examples.py) checks ten base cases of the published obstruction by breadth-first search. The [output](verification/examples.csv) records the exact lengths. The general lower bound is due to Douglas and Mghirbi.

[Local156.lean](code/Local156.lean) contains the local expansion theorem. [Partner156.lean](code/Partner156.lean) proves the prescribed-state, image and extension statements. The finite obstruction is proved in [Obstruction156.lean](code/Obstruction156.lean). The asymptotic notation in the text summarizes explicit finite quantifiers.

## Reproducibility

The [proof project](code/) contains 223 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and formalization and generated most of the text. The author reviewed the original manuscript and its proofs. No human review is claimed for the additions or for the Lean code. Original files are distributed under [CC BY 4.0](LICENSE).
