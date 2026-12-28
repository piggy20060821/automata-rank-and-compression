# A square bound for every defect in strongly connected automata of high minimum rank

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 2026-12-28 · Preprint v1.0.0

[PDF · 6 pages](paper/high-minimum-rank.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/1beab407b2728dce751ae37b9da3581a2de11a24/high-minimum-rank/code) · [Verification log](verification/lean.log)

## Result

Let an *n*-state complete deterministic automaton be strongly connected, with minimum rank *r*. If 3*r* ≥ *n*, every attainable defect *k* can be reached or exceeded in at most *k*² letters. Whatever prefix led to defect *i* < *n* − *r*, another decrease in rank takes at most 2*i* + 1 additional letters. For each positive *i* a binary example attains this local bound. This does not settle unrestricted synchronization.

## Proof map

- [Unsigned differences](code/CutRows175.lean) and [the bound on colliding fibres](code/Singletons175.lean) underlie the argument. A collision creates a double contribution to the pushed row.
- [PrefixBound](code/PrefixBound.lean) and [ThirdSquare175](code/ThirdSquare175.lean) give the local and global results. [Savings](code/Savings.lean) caps the dimension cost and sums the correction, including the integer floor.
- [CycleFold](code/CycleFold.lean) defines the family on 3*r* states. [Sharpness](code/Sharpness.lean) proves both exact optima for all *r* ≥ 1, with a global length 5*r* − 1 and a local length 2*r* + 1.
- Lean uses a functional on one transversal. The graph interpretation, pair search and additional illustrative examples are explained on paper. Run [the independent finite checks](verification/audit.py) with Python 3.10 or newer for the small cases, including all ordered pairs of transformations on two through four states. The file [audit.log](verification/audit.log) gives the recorded output.

## Reproducibility

The [proof project](code/) includes all 22 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Use Python 3.10 or newer. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and Lean formalization and generated most of the text. The author reviewed and understood the problem and the main theorem statement. The detailed proofs and the Lean source have not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
