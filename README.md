# Rank and compression in finite automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

These six preprints study the images of words in finite automata, from the rank of a transformation to the fate of a single state. Each directory is a self-contained Lean 4 project with its own copy of the necessary local modules. The projects share the same Lean and Mathlib versions.

The general quadratic Černý conjecture remains open in this work. Each article has a separate [BibTeX entry](preprints.bib). The links below identify each paper and the precise scope of its Lean proofs.

### [A binary counterexample to the conjectured minimum-rank bound at period three](period-three-minimum-rank/)

On 5m states, two letters suffice to force exactly 9m² − 21m + 13 steps to reach rank three at period three. This disproves the estimate proposed at the end of §3.3 by Kari, Ryzhikov and Varonka (DLT 2019). The more general constructions in Sections 3 and 4 are proved on paper.

[PDF · 6 pages](period-three-minimum-rank/paper/period-three-minimum-rank.pdf) · [DOI 10.5281/zenodo.25550741](https://doi.org/10.5281/zenodo.25550741) · [Download source archive](https://zenodo.org/records/25550741/files/period-three-minimum-rank-lean-sources.zip?download=1) · [Hexagon 2612.06392v1](https://hexagonmath.org/2612.06392v1) · [LaTeX](period-three-minimum-rank/paper/main.tex) · [Lean theorem](period-three-minimum-rank/code/Proofs/PeriodThree.lean#L247) · [Unbounded gap](period-three-minimum-rank/code/Proofs/PeriodThree.lean#L232) · [Replay log](period-three-minimum-rank/verification/lean.log)

### [The minimum-rank conjecture for one-cluster automata](one-cluster-minimum-rank/)

If a letter has just one cycle, a word of length at most (n − r)² attains the true minimum rank r. The automaton may be nonsynchronizing. For a cyclic permutation letter and r < n, the bound improves by r(r − 1)/2. The six-state automaton on page 2 attains this sharper bound.

[PDF · 8 pages](one-cluster-minimum-rank/paper/one-cluster-minimum-rank.pdf) · [DOI 10.5281/zenodo.25299738](https://doi.org/10.5281/zenodo.25299738) · [Download source archive](https://zenodo.org/records/25299738/files/one-cluster-minimum-rank-lean-sources.zip?download=1) · [LaTeX](one-cluster-minimum-rank/paper/main.tex) · [Figure](one-cluster-minimum-rank/paper/pairs.pdf)

[34 Lean modules](one-cluster-minimum-rank/code/Proofs/ClusterRank.lean) · [Square bound](one-cluster-minimum-rank/code/Proofs/OneClusterRank133.lean#L69) · [Circular case](one-cluster-minimum-rank/code/Proofs/OneClusterRank133.lean#L79) · [Replay log](one-cluster-minimum-rank/verification/replay.log)

### [Ordered pairs and a uniform cubic bound for minimum-rank words](ordered-pairs-rank-bounds/)

A complete deterministic automaton on n states admits a word of minimum rank of length at most (12998/90000)n³ + O(n²), uniformly over alphabets. This improves the leading term for reset words. The proof has a large quadratic remainder.

[PDF · 11 pages](ordered-pairs-rank-bounds/paper/ordered-pairs-rank-bounds.pdf) · [DOI 10.5281/zenodo.25242615](https://doi.org/10.5281/zenodo.25242615) · [Download source archive](https://zenodo.org/records/25242615/files/ordered-pairs-rank-bounds-lean-sources.zip?download=1) · [Hexagon 2612.02394v1](https://hexagonmath.org/abs/2612.02394v1) · [LaTeX](ordered-pairs-rank-bounds/paper/main.tex)

To compile the [Hexagon preprint](https://hexagonmath.org/pdf/2612.02394v1) locally, keep [profile.pdf](ordered-pairs-rank-bounds/paper/profile.pdf) and [regions.pdf](ordered-pairs-rank-bounds/paper/regions.pdf) beside `main.tex`. The [paper directory](ordered-pairs-rank-bounds/paper/) and the Zenodo source archive include both figures.

[76 Lean modules](ordered-pairs-rank-bounds/code/Proofs/RankBounds.lean) · [Rank threshold](ordered-pairs-rank-bounds/code/Proofs/Rank114.lean#L55) · [Reset words](ordered-pairs-rank-bounds/code/Proofs/Rank114.lean#L84) · [Replay log](ordered-pairs-rank-bounds/verification/lean.log)

### [A monolith obstruction and sharp rank bounds for finite automata](monolith-ranks-and-radicals/)

A proper monolith obstructs simplicity of the complex augmentation algebra. An irreducible eight-state binary circular automaton has exactly the word ranks 1, 3 and 8. The paper also establishes sharp order bounds and studies radical products.

[PDF · 38 pages](monolith-ranks-and-radicals/paper/monolith-ranks-and-radicals.pdf) · [DOI 10.5281/zenodo.25242807](https://doi.org/10.5281/zenodo.25242807) · [Download source archive](https://zenodo.org/records/25242807/files/monolith-ranks-and-radicals-lean-sources.zip?download=1) · [Hexagon 2612.00308v2](https://hexagonmath.org/abs/2612.00308v2) · [LaTeX](monolith-ranks-and-radicals/paper/main.tex)

[52 Lean modules](monolith-ranks-and-radicals/code/Proofs/CircularAutomata.lean) · [Monolith obstruction](monolith-ranks-and-radicals/code/Proofs/ProperMonolith102.lean#L50) · [Eight-state witness](monolith-ranks-and-radicals/code/Proofs/EightIrreducible103.lean#L73) · [Replay log](monolith-ranks-and-radicals/verification/lean.log)

### [Avoiding a state by counting suffix images](avoiding-a-state/)

For N = n − |P| + 1, some word of length at most N(N + 1)/2 − min(2, N − 1) omits at least one member of P whenever this is possible. No connectivity or synchronization hypothesis is needed.

[PDF · 7 pages](avoiding-a-state/paper/avoiding-a-state.pdf) · [LaTeX](avoiding-a-state/paper/main.tex) · [Zenodo v2 · DOI 10.5281/zenodo.25337336](https://doi.org/10.5281/zenodo.25337336) · [Download source archive](https://zenodo.org/records/25337336/files/avoiding-a-state-lean-sources.zip?download=1) · [Hexagon · first version](https://hexagonmath.org/abs/2612.02734v1)

[20 Lean modules](avoiding-a-state/code/Proofs/AvoidingState.lean) · [Target set](avoiding-a-state/code/Proofs/Omit146.lean#L69) · [One state](avoiding-a-state/code/Proofs/Omit146.lean#L100) · [Replay log](avoiding-a-state/verification/lean.log) · [Finite checks](avoiding-a-state/checks/triangle.py)

### [A one-quarter bound for merging a specified state](merging-a-specified-state/)

In a strongly connected synchronizing automaton, a specified state merges with some other initial state in n²/4 + O(n^(5/3)) letters. A separate square-root estimate can give a better bound at finite sizes.

[PDF · 6 pages](merging-a-specified-state/paper/merging-a-specified-state.pdf) · [DOI 10.5281/zenodo.25242883](https://doi.org/10.5281/zenodo.25242883) · [Download source archive](https://zenodo.org/records/25242883/files/merging-a-specified-state-lean-sources.zip?download=1) · [Hexagon 2612.02740v1](https://hexagonmath.org/abs/2612.02740v1) · [LaTeX](merging-a-specified-state/paper/main.tex)

[33 Lean modules](merging-a-specified-state/code/Proofs/MergingState.lean) · [One-quarter estimate](merging-a-specified-state/code/Proofs/Quarter113.lean#L88) · [Square-root estimate](merging-a-specified-state/code/Proofs/Quadratic113.lean#L95) · [Replay log](merging-a-specified-state/verification/lean.log)

## Checking a theorem

From the selected paper directory, with [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The verifier compiles the local modules into an empty temporary directory with warnings treated as errors. It checks the axiom reports for the indicated theorems and replays each local module with `leanchecker`. External packages use their pinned caches. Numerical suffixes in module and namespace names are internal proof identifiers.

The six projects contain 220 local module copies, including 196 distinct Lean source files. For a map of the formalized statements, open the relevant article directory. Corollary 8 of the one-cluster paper is proved in the text. The monolith paper also contains classifications and equality constructions proved in the text, and the avoiding-word paper gives the running-time analysis in the text.

## Provenance

OpenAI Codex assisted with the research, proof development, formalization, computations and writing. The text was primarily AI-generated. Human review covered the problem and main theorem statements. The detailed proofs and Lean sources have not been checked by a human. The repository includes kernel replay logs and separate finite checks.

## License

The original material is available under [CC BY 4.0](LICENSE). Please cite the individual preprint you use and credit Xinping Su.
