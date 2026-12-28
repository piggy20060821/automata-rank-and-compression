# Subcubic minimum-rank words from a transitive permutation subalphabet

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 2026-12-28 · Preprint v1.0.0

[PDF · 6 pages](paper/transitive-permutation-rank.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/6483865a1deaf1b6e3a9f4c1c9c30a0b1f6d109e/transitive-permutation-rank/code) · [Verification log](verification/lean.log)

## Result

In any n-state complete deterministic automaton where the bijective letters act transitively, there is a word w of minimum rank satisfying

    |w|^14 ≤ 64 · 40990^14 · n^41 · (1 + floor(log₂ n))^4.

Length counts original letters. The singular letters have unrestricted ranks. This is a subcubic bound, including for reset when possible. The quadratic target in [Problem 12.37 of Araújo, Cameron and Steinberg](https://arxiv.org/pdf/1511.03184#page=104) remains open here.

## Proof map

- [Marginal150](code/Marginal150.lean) supplies short tests for individual sets. The row span in [Detectors193](code/Detectors193.lean) detects strict changes. [Activity193](code/Activity193.lean) uses one additional test on the union of the sets with positive excess.
- [Accuracy193](code/Accuracy193.lean), [Total193](code/Total193.lean) and [Power193](code/Power193.lean) turn a decrease of one inverse set into the stated finite bound.
- [Threshold193](code/Threshold193.lean) handles both minimum rank and reset. [UniformSaving](code/UniformSaving.lean) relates the letter hypothesis to injective words and proves the uniform little-oh statement with an integer cutoff.
- Run [the finite check](verification/audit.py) in Python 3.10 or newer. It uses exact elimination and subset search, first through four states up to conjugating the first letter, then on samples and specific families. The [output](verification/audit.log) includes 84,421 detector tests over 1,924 strongly connected cases. These are auxiliary checks.

## Reproducibility

The [proof project](code/) includes all 422 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Use Python 3.10 or newer. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and Lean formalization and generated most of the text. The author reviewed and understood the problem and the main theorem statement. The detailed proofs and the Lean source have not been reviewed by a human. Original files are distributed under [CC BY 4.0](LICENSE).
