# Three-query linear locally decodable codes of subexponential length over every field

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 2026-12-28 · Preprint v1.0.0

[PDF · 7 pages](paper/integer-three-query-codes.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/51a5778337230fc8797674e66aaa54d3520a75d0/integer-three-query-codes/code) · [Verification log](verification/lean.log)

For every k > 16 the paper constructs one zero-one matrix. For each message coordinate, N/8 pairwise disjoint triples of its N columns recover the corresponding unit column with signs (+,−,−) over the integers. Its length satisfies log log N = O(√(log k log log k)). This answers the three-query question over the complex numbers in [Efremenko’s thesis, Section 5.1](https://www.cs.tau.ac.il/~amnon/Students/klim.efremenko.thesis.pdf#page=49). The decoder reads message symbols through three encoded positions. It does not give local correction of every encoded position.

## From the theorem to the source

- [Universal.lean](code/Universal.lean) states the all-fields theorem as **ThreeRead.integer_ldc**. Probability is stated as an exact count of successful choices.
- [TreeGate.lean](code/TreeGate.lean) and [SignedTriples.lean](code/SignedTriples.lean) verify the table, the signed integer identity and disjointness. [ClosedMasks.lean](code/ClosedMasks.lean) proves closure under the changes to visible values.
- [IntegerDesigns.lean](code/IntegerDesigns.lean) uses prime powers and intersections. [LengthBound.lean](code/LengthBound.lean) and [Recovery.lean](code/Recovery.lean) give the explicit and asymptotic length bounds.
- [FairBits.lean](code/FairBits.lean) proves relative distance at least 1/8 and the guarantee for additive abelian groups. Uniform triples tolerate a 1/32 error fraction at success probability 3/4. The fixed fair-bit procedure tolerates 1/40 at the same probability.

Running `python3 -B verification/audit.py` from this directory reproduces [audit.log](verification/audit.log). These additional finite tests include all 192 local inputs and one complete recovery equation across 53,130 rows. The general proofs do not depend on the script.

## Reproducibility

The [proof project](code/) includes all 14 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Use Python 3.10 or newer. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and Lean formalization and generated most of the text. The author reviewed and understood the problem and the main theorem statement. The detailed proofs and the Lean source have not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
