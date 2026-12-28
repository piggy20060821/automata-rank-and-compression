# Subcubic minimum-rank words from a bounded number of cycles

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 2026-12-28 · Preprint v1.0.0

[PDF · 7 pages](paper/bounded-cycle-rank.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/24cc653b94caa749849eff43096ad55e7395e753/bounded-cycle-rank/code) · [Verification log](verification/lean.log)

## Result

Suppose each terminal strongly connected component admits a word of length at most b whose action on the component has at most q directed cycles. Write n for the total number of states and D = (8q)^(q+1). A minimum-rank word w satisfies

    |w|^D ≤ (C_q (4b + 3))^D n^(3D − 1)

for a suitable choice of w and a constant depending only on q. In particular this applies to a single global witness and to synchronization whenever possible. The lengths of the individual cycles and all other transformations are unrestricted. The bound is subcubic for bounded b and fixed q. It does not prove the quadratic conjecture.

## Proof map

- [Cycle construction](code/Cycles192.lean) supplies a distribution on actual words. [Protocol192](code/Protocol192.lean) states the more general hypotheses. [Light192](code/Light192.lean) and [Gap192](code/Gap192.lean) bound the excess outside the heavy coordinates.
- Strictly decreasing minima are compared with a short list. [Doubling192](code/Doubling192.lean), [Scale192](code/Scale192.lean) and [Anchors192](code/Anchors192.lean) implement the finite analysis. [UniformRows](code/UniformRows.lean) proves the power bound for general uniform rows, with arbitrary experiment length.
- [ComponentScale](code/ComponentScale.lean) chooses the scale separately in each component. [ExactCycleBound](code/ExactCycleBound.lean) is the entry point for the paper's exponent, including the case of different words in different terminal components. For q = 2 its denominator is 4096. The preliminary estimate in [Saving192](code/Saving192.lean) uses one common scale and gives 4097 instead. [UniformCycles](code/UniformCycles.lean) expresses the uniform little-oh consequence.
- The proof of the asymptotic statement in the paper uses real estimates. The Lean proof uses integer powers and finite lists. The introductory separation examples are on paper. [Independent rational checks](verification/audit.py) include the strongly connected binary cases through four states up to conjugacy of the first letter, the standard Černý family through twelve states, and further seeded samples. See [audit.log](verification/audit.log).

## Reproducibility

The [proof project](code/) includes all 422 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Use Python 3.10 or newer. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and Lean formalization and generated most of the text. The author reviewed and understood the problem and the main theorem statement. The detailed proofs and the Lean source have not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
