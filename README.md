# Finite automata and locally decodable codes

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

The papers here concern finite automata and locally decodable codes. Earlier notes and revised proofs are linked by topic. Each entry links the paper to its mathematical statements in Lean. Each directory is a self-contained Lean 4 project with its own copy of the necessary local modules. The projects share the same Lean and Mathlib versions.

The general quadratic Černý conjecture remains open in this work. Each article has a separate [BibTeX entry](preprints.bib). The links below identify each paper and the precise scope of its Lean proofs.

## Reading guide · 1 January 2027

- **Maximum pair distance.** The [binary classification](extremal-pairs/) determines the whole automaton from the merging time of one pair at the upper bound, for five or more states.
- **Prescribed-state merging.** Read the [joint treatment](prescribed-state-merging/paper/prescribed-state-merging.pdf). It corrects the status of the linear conjecture, incorporates the earlier note and improves the finite bound. The binary lower bound is due to [Douglas and Mghirbi](https://doi.org/10.5281/zenodo.25461657).
- **Reaching minimum rank.** The [one-third paper](one-third-rank-reduction/) gives a subcubic bound for reaching one third of the states in a large synchronizing automaton. Its revision also gives a cubic bound for arbitrary attainable targets. The [low-rank commutator theorem](low-rank-commutators/) gives a subcubic bound all the way to minimum rank under a hypothesis on the letters. For a single set, see the [missing-distance theorem](ordered-pairs-rank-bounds/). For counts of slow sets, see the [compression distribution](slow-compression/).
- **Two cycles.** The [exact-length formulas](two-cycle-thresholds/) distinguish synchronization of the whole automaton from extension of a specified subset.
- **Fractional coverage.** The [revised study](fractional-mergers/) gives a sharp lower certificate from the ranks of the letters. A [small checker](fractional-mergers/verification/rank_budget.py) turns a supplied feasible cover into a reset word.
- **Invariant spaces and rank obstructions.** The [extended treatment](monolith-ranks-and-radicals/) develops the six-state example from the [early collection](https://doi.org/10.5281/zenodo.24707138). The [matrix mortality revision](https://doi.org/10.5281/zenodo.24784251) concerns a separate question.

The archive links below identify the specific deposited versions. The revised PDFs and verification logs are available here alongside the earlier references.

## Preprint of 1 January 2027

### [Binary automata with a maximally distant pair of states](extremal-pairs/)

[Casas and Montoya, p. 964](https://www.m-hikari.com/ams/ams-2018/ams-17-20-2018/p/montoyaAMS17-20-2018.pdf#page=6) found a four-state exception and asked whether there could be infinitely many. In a complete deterministic two-letter automaton with at least five states, a single pair requiring $n(n-1)/2$ letters to merge forces the entire Černý transition table up to relabelling. The reset threshold is then $(n-1)^2$. At four states, two exceptional tables with pair distance six have reset thresholds nine and eight.

The proof uses the distance ordering of Casas and Montoya and the cycle lemma of [Gonze](https://hdl.handle.net/2078.5/169526). A relative map has exactly one incoming pair from outside each nonempty proper union of final orbit blocks. Applying this fact to the last block and the last two blocks together forces the cyclic order.

[PDF · 9 pages](extremal-pairs/paper/extremal-pairs.pdf) · [LaTeX](extremal-pairs/paper/main.tex) · [Zenodo · 10.5281/zenodo.25865952](https://doi.org/10.5281/zenodo.25865952) · [Source archive](https://zenodo.org/records/25865952/files/extremal-pairs-sources.zip?download=1) · [Hexagon 2701.00521v1](https://hexagonmath.org/2701.00521v1)

[28 Lean modules](extremal-pairs/code/) · [Unique entry](extremal-pairs/code/WideEntry206.lean#L68) · [Classification](extremal-pairs/code/WideClassify206.lean#L113) · [Equivalence](extremal-pairs/code/WideConverse206.lean#L77) · [Reset threshold](extremal-pairs/code/WideCost206.lean#L121) · [Four states](extremal-pairs/code/BoundaryFour.lean#L73) · [Kernel replay](extremal-pairs/verification/lean.log) · [All five-state tables](extremal-pairs/verification/all5.cpp)

## Three preprints of 31 December 2026

### [Exact reset and extension lengths for the two-cycle automata of Kisielewicz and Szykuła](two-cycle-thresholds/)

For $m\geq 3$, the $(2m-1)$-state automaton of [Kisielewicz and Szykuła](https://arxiv.org/pdf/1608.01268#page=5) has reset threshold $2m^2-3m+4$, saving $m-2$ letters over their displayed word. Both of their parity-dependent lengths for extending the shorter cycle are optimal. As [Wu and Peng](https://doi.org/10.5281/zenodo.25436465) observed, this particular set cannot be reached as the image of all states.

[PDF · 5 pages](two-cycle-thresholds/paper/two-cycle-thresholds.pdf) · [LaTeX](two-cycle-thresholds/paper/main.tex) · [Zenodo · 10.5281/zenodo.25838584](https://doi.org/10.5281/zenodo.25838584) · [Source archive](https://zenodo.org/records/25838584/files/two-cycle-thresholds-sources.zip?download=1) · [Hexagon 2612.13394v1](https://hexagonmath.org/2612.13394v1)

[17 Lean modules](two-cycle-thresholds/code/) · [Reset](two-cycle-thresholds/code/Sharp202.lean#L99) · [Odd extension](two-cycle-thresholds/code/Sharp202.lean#L135) · [Even extension](two-cycle-thresholds/code/Sharp202.lean#L116) · [Cycle profiles](two-cycle-thresholds/code/Sharp202.lean#L52) · [Kernel replay](two-cycle-thresholds/verification/lean.log) · [Finite checks](two-cycle-thresholds/verification/audit.py)

### [Counting state sets with long compression times](slow-compression/)

The Frankl–Pin bound limits the first compression time of a single set. Here a counting theorem bounds how many sets of each size can have long finite compression times. Among all $n$-state automata with $n\geq4$, the maximum number of $k$-sets requiring at least four letters and admitting a compression is $\binom{n-3}{k}+3\binom{n-3}{k-1}$ for $2\leq k\leq n$. The classical Černý automaton attains it.

[PDF · 7 pages](slow-compression/paper/slow-compression.pdf) · [LaTeX](slow-compression/paper/main.tex) · [Zenodo · 10.5281/zenodo.25839275](https://doi.org/10.5281/zenodo.25839275) · [Source archive](https://zenodo.org/records/25839275/files/slow-compression-sources.zip?download=1) · [Hexagon 2612.13412v1](https://hexagonmath.org/2612.13412v1)

[28 Lean modules](slow-compression/code/) · [Distribution](slow-compression/code/WideLoss204.lean#L137) · [Sharp family](slow-compression/code/WideOrder204.lean#L117) · [Four-step bound](slow-compression/code/EarlyLoss.lean#L163) · [Attainment](slow-compression/code/EarlyCycle.lean#L120) · [Kernel replay](slow-compression/verification/lean.log) · [Finite checks](slow-compression/verification/audit.py)

### [Subcubic minimum-rank words from low-rank commutators](low-rank-commutators/)

If the real ranks of all letter commutators are bounded by a fixed constant, the shortest length of a word attaining the true minimum rank is $o(n^3)$, uniformly over alphabets. The result permits polylogarithmic growth of the rank bound. An edited grid separates the condition from transitive permutation letters and from a bounded number of cycles in a short word. The result requires no strong connectivity and leaves the general quadratic bound open.

[PDF · 9 pages](low-rank-commutators/paper/low-rank-commutators.pdf) · [LaTeX](low-rank-commutators/paper/main.tex) · [Zenodo · 10.5281/zenodo.25841001](https://doi.org/10.5281/zenodo.25841001) · [Source archive](https://zenodo.org/records/25841001/files/low-rank-commutators-sources.zip?download=1) · [Hexagon 2612.13470v1](https://hexagonmath.org/2612.13470v1)

[456 Lean modules](low-rank-commutators/code/) · [Commutator bound](low-rank-commutators/code/UniformRate.lean#L100) · [Real rate](low-rank-commutators/code/LogRate.lean#L74) · [Growing rank](low-rank-commutators/code/LogLimit.lean#L63) · [Grid](low-rank-commutators/code/EditedGrid.lean#L178) · [Kernel replay](low-rank-commutators/verification/lean.log) · [Finite checks](low-rank-commutators/verification/audit.py)

The three directories include earlier proof dependencies to allow independent builds. Against [the preceding repository snapshot](https://github.com/piggy20060821/automata-rank-and-compression/tree/feb3efa52a9ddacc1f1178807299d2feaadf0b5b), 2 of 17, 9 of 28 and 285 of 456 Lean files, respectively, are identical. These counts describe source reuse. Each introduction distinguishes the new conclusions from the results on which they build.

All three papers were prepared with substantial assistance from OpenAI Codex. The author reviewed the problems and main theorem statements. The detailed proofs and Lean sources have not been reviewed by a human. Each project reports its own formal coverage and independent finite tests.

## Five preprints of 28 December 2026

### [Three-query linear locally decodable codes of subexponential length over every field](integer-three-query-codes/)

One zero-one matrix and one set of query positions work over every field, including the complex numbers. For each message coordinate, $N/8$ disjoint triples recover that coordinate by the same signed sum over the integers. The length satisfies $\log\log N=O(\sqrt{\log k\,\log\log k})$. This answers [Efremenko’s question on three-query decoding over the complex numbers](https://www.cs.tau.ac.il/~amnon/Students/klim.efremenko.thesis.pdf#page=49). The decoder recovers a message symbol. Local correction of arbitrary encoded symbols remains a separate problem.

[PDF · 7 pages](integer-three-query-codes/paper/integer-three-query-codes.pdf) · [LaTeX](integer-three-query-codes/paper/main.tex) · [Zenodo · 10.5281/zenodo.25717910](https://doi.org/10.5281/zenodo.25717910) · [Source archive](https://zenodo.org/records/25717910/files/integer-three-query-codes-sources.zip?download=1) · [Hexagon 2612.10344v1](https://hexagonmath.org/2612.10344v1)

[14 Lean modules](integer-three-query-codes/code/) · [All fields](integer-three-query-codes/code/Universal.lean#L25) · [Length](integer-three-query-codes/code/Recovery.lean#L128) · [Fair bits](integer-three-query-codes/code/FairBits.lean#L62) · [Abelian groups](integer-three-query-codes/code/FairBits.lean#L92) · [Kernel replay](integer-three-query-codes/verification/lean.log) · [Finite checks](integer-three-query-codes/verification/audit.py)

### [A square bound for every defect in strongly connected automata of high minimum rank](high-minimum-rank/)

In a strongly connected automaton of minimum rank $r\ge n/3$, a word of length at most $k^2$ attains rank at most $n-k$ for every $0\le k\le n-r$. After any prefix of defect $i<n-r$, another rank drop takes at most $2i+1$ letters. Binary examples attain the local bound for every positive $i$.

[PDF · 6 pages](high-minimum-rank/paper/high-minimum-rank.pdf) · [LaTeX](high-minimum-rank/paper/main.tex) · [Zenodo · 10.5281/zenodo.25718864](https://doi.org/10.5281/zenodo.25718864) · [Source archive](https://zenodo.org/records/25718864/files/high-minimum-rank-sources.zip?download=1) · [Hexagon 2612.10375v1](https://hexagonmath.org/2612.10375v1)

[22 Lean modules](high-minimum-rank/code/) · [Every defect](high-minimum-rank/code/ThirdSquare175.lean#L46) · [Minimum rank](high-minimum-rank/code/ThirdSquare175.lean#L56) · [Prefix bound](high-minimum-rank/code/PrefixBound.lean#L40) · [Sharp local examples](high-minimum-rank/code/Sharpness.lean#L185) · [Kernel replay](high-minimum-rank/verification/lean.log) · [Finite checks](high-minimum-rank/verification/audit.py)

### [Subcubic minimum-rank words from a transitive permutation subalphabet](transitive-permutation-rank/)

If the bijective letters act transitively on all states, a word of minimum rank has length $O(n^{41/14}\log^{2/7}(2n))$. The remaining letters can have arbitrary ranks. The bound counts letters in the given alphabet and applies to reset words when synchronization is possible.

[PDF · 6 pages](transitive-permutation-rank/paper/transitive-permutation-rank.pdf) · [LaTeX](transitive-permutation-rank/paper/main.tex) · [Zenodo · 10.5281/zenodo.25719788](https://doi.org/10.5281/zenodo.25719788) · [Source archive](https://zenodo.org/records/25719788/files/transitive-permutation-rank-sources.zip?download=1) · [Hexagon 2612.10416v1](https://hexagonmath.org/2612.10416v1)

[422 Lean modules](transitive-permutation-rank/code/) · [Minimum rank](transitive-permutation-rank/code/Threshold193.lean#L33) · [Reset](transitive-permutation-rank/code/Threshold193.lean#L43) · [Uniform bound](transitive-permutation-rank/code/UniformSaving.lean#L67) · [Kernel replay](transitive-permutation-rank/verification/lean.log) · [Finite checks](transitive-permutation-rank/verification/audit.py)

### [Subcubic minimum-rank words from a bounded number of cycles](bounded-cycle-rank/)

Each terminal component may have its own word of length at most $b$ with at most $q$ directed cycles there. With $D=(8q)^{q+1}$, some word of minimum rank has length $O_q((b+1)n^{3-1/D})$. This is subcubic for fixed $q$ and bounded $b$. The lengths of the cycles can vary freely.

[PDF · 7 pages](bounded-cycle-rank/paper/bounded-cycle-rank.pdf) · [LaTeX](bounded-cycle-rank/paper/main.tex) · [Zenodo · 10.5281/zenodo.25720520](https://doi.org/10.5281/zenodo.25720520) · [Source archive](https://zenodo.org/records/25720520/files/bounded-cycle-rank-sources.zip?download=1) · [Hexagon 2612.10460v1](https://hexagonmath.org/2612.10460v1)

[422 Lean modules](bounded-cycle-rank/code/) · [Terminal components](bounded-cycle-rank/code/ExactCycleBound.lean#L21) · [Global witness](bounded-cycle-rank/code/ExactCycleBound.lean#L37) · [Reset](bounded-cycle-rank/code/ExactCycleBound.lean#L46) · [Uniform bound](bounded-cycle-rank/code/UniformCycles.lean#L20) · [Kernel replay](bounded-cycle-rank/verification/lean.log) · [Finite checks](bounded-cycle-rank/verification/audit.py)

### [Fractional coverage of joint mergers and the cost of a reset word](fractional-mergers/)

Assign nonnegative weights to words so that each group of $k$ states is merged with total weight at least one. Minimize the weighted sum of word lengths. We determine the worst ratio of the reset threshold to this cost for fixed $k$, for growing $k=n^{o(1)}$, and for $k\sim n^\theta$ with $0<\theta<1$. In the last regime the ratio tends to $\lceil1/\theta\rceil$. All three limits also hold in the strongly connected binary class.

[Revised PDF · 11 pages](fractional-mergers/paper/fractional-mergers.pdf) · [LaTeX](fractional-mergers/paper/main.tex) · [Zenodo · 10.5281/zenodo.25722983](https://doi.org/10.5281/zenodo.25722983) · [Source archive](https://zenodo.org/records/25722983/files/fractional-mergers-sources.zip?download=1) · [Hexagon 2612.10512v1](https://hexagonmath.org/2612.10512v1)

[264 Lean modules](fractional-mergers/code/) · [Letter-rank certificate](fractional-mergers/code/RankBudget.lean) · [Fixed groups](fractional-mergers/code/SharpRatios.lean#L33) · [Growing groups](fractional-mergers/code/SharpRatios.lean#L38) · [Power growth](fractional-mergers/code/SharpRatios.lean#L46) · [Pair constant](fractional-mergers/code/PairConstant.lean#L106) · [Kernel replay](fractional-mergers/verification/lean.log) · [Finite checks](fractional-mergers/verification/audit.py)

## Three preprints of 27 December 2026

### [Polynomially superlinear state avoidance in binary synchronizing automata](binary-state-avoidance/)

For every fixed ε > 0 and all sufficiently large n, we construct a strongly connected synchronizing automaton with two letters in which at least (1 − ε)n states each require $\Omega_{\varepsilon}(n^{3/2}/\sqrt{\log n})$ letters to avoid. Every pair still merges within 3n/2 letters. The construction extends [Abdul-Hadi’s two-cycle examples](https://hexagonmath.org/2612.08258v1). This is a lower bound for a family of automata. The [earlier avoidance paper](avoiding-a-state/) gives an upper bound for arbitrary automata.

[PDF · 7 pages](binary-state-avoidance/paper/binary-state-avoidance.pdf) · [LaTeX](binary-state-avoidance/paper/main.tex) · [Zenodo · 10.5281/zenodo.25666048](https://doi.org/10.5281/zenodo.25666048) · [Source archive](https://zenodo.org/records/25666048/files/binary-state-avoidance-sources.zip?download=1) · [Hexagon 2612.08614v1](https://hexagonmath.org/2612.08614v1)

[30 Lean modules](binary-state-avoidance/code/) · [Hard states](binary-state-avoidance/code/Density166.lean#L95) · [Exact target size](binary-state-avoidance/code/TargetSize.lean#L20) · [Typical sets](binary-state-avoidance/code/TypicalSets.lean#L77) · [Kernel replay](binary-state-avoidance/verification/lean.log) · [Finite checks](binary-state-avoidance/verification/audit.py)

### [A subquadratic bound for merging a prescribed state in synchronizing automata](prescribed-state-merging/)

A prescribed state merges with a partner from any specified image of rank at least two reached in O(n) steps, in total time o(n²). For an unrestricted partner the finite bound now reads 4μ ≤ n² + (6j² + 8j + 6)n, with j the ceiling of the cube root of n. The earlier correction was (10j² + 12j)n. [Douglas and Mghirbi, Theorem B](https://doi.org/10.5281/zenodo.25461657) refute the linear conjecture with a binary family requiring Ω(n^(3/2)) letters.

[Revised PDF · 10 pages](prescribed-state-merging/paper/prescribed-state-merging.pdf) · [LaTeX](prescribed-state-merging/paper/main.tex) · [v1 · 10.5281/zenodo.25666512](https://doi.org/10.5281/zenodo.25666512) · [v1 sources](https://zenodo.org/records/25666512/files/prescribed-state-merging-sources.zip?download=1) · [Hexagon 2612.08622v1](https://hexagonmath.org/2612.08622v1)

[223 Lean modules](prescribed-state-merging/code/) · [Prescribed state](prescribed-state-merging/code/Partner156.lean#L54) · [Partner in a short image](prescribed-state-merging/code/Partner156.lean#L29) · [Extension](prescribed-state-merging/code/Partner156.lean#L68) · [Kernel replay](prescribed-state-merging/verification/lean.log) · [Finite estimate](prescribed-state-merging/code/CoupledCover.lean#L116)

### [Subcubic rank reduction to one third in synchronizing automata](one-third-rank-reduction/)

A synchronizing automaton can reach rank ⌊n/3⌋ at cost o(n³) for large n. For every attainable target r, including in nonsynchronizing automata, the revised paper bounds the remaining cost by a binomial difference and the full cost by (19/162)(n−r)³ + o(n³). The error is uniform on the n³ scale. [Wang and Dong](https://arxiv.org/abs/2612.32328v2) give a stronger coefficient for synchronization.

[Revised PDF · 11 pages](one-third-rank-reduction/paper/one-third-rank-reduction.pdf) · [LaTeX](one-third-rank-reduction/paper/main.tex) · [v1 · 10.5281/zenodo.25666813](https://doi.org/10.5281/zenodo.25666813) · [v1 sources](https://zenodo.org/records/25666813/files/one-third-rank-reduction-sources.zip?download=1) · [Hexagon 2612.08625v1](https://hexagonmath.org/2612.08625v1)

[242 Lean modules](one-third-rank-reduction/code/) · [One third](one-third-rank-reduction/code/ThirdAll157.lean#L78) · [Attainable target](one-third-rank-reduction/code/ThirdAll157.lean#L66) · [Strong connectivity](one-third-rank-reduction/code/ThirdReach157.lean#L83) · [Kernel replay](one-third-rank-reduction/verification/lean.log) · [Suffix cost](one-third-rank-reduction/code/FinalStretch.lean#L28) · [General bound](one-third-rank-reduction/code/FinalStretch.lean#L113)

## Earlier preprints

### [A binary counterexample to the conjectured minimum-rank bound at period three](period-three-minimum-rank/)

On 5m states, two letters suffice to force exactly 9m² − 21m + 13 steps to reach rank three at period three. This disproves the estimate proposed at the end of §3.3 by Kari, Ryzhikov and Varonka (DLT 2019). The more general constructions in Sections 3 and 4 are proved on paper.

[PDF · 6 pages](period-three-minimum-rank/paper/period-three-minimum-rank.pdf) · [DOI 10.5281/zenodo.25550741](https://doi.org/10.5281/zenodo.25550741) · [Download source archive](https://zenodo.org/records/25550741/files/period-three-minimum-rank-lean-sources.zip?download=1) · [Hexagon 2612.06392v1](https://hexagonmath.org/2612.06392v1) · [LaTeX](period-three-minimum-rank/paper/main.tex) · [Lean theorem](period-three-minimum-rank/code/Proofs/PeriodThree.lean#L247) · [Unbounded gap](period-three-minimum-rank/code/Proofs/PeriodThree.lean#L232) · [Replay log](period-three-minimum-rank/verification/lean.log)

### [The minimum-rank conjecture for one-cluster automata](one-cluster-minimum-rank/)

If a letter has just one cycle, a word of length at most (n − r)² attains the true minimum rank r. The automaton may be nonsynchronizing. For a cyclic permutation letter and r < n, the bound improves by r(r − 1)/2. The six-state automaton on page 2 attains this sharper bound.

[PDF · 8 pages](one-cluster-minimum-rank/paper/one-cluster-minimum-rank.pdf) · [DOI 10.5281/zenodo.25299738](https://doi.org/10.5281/zenodo.25299738) · [Download source archive](https://zenodo.org/records/25299738/files/one-cluster-minimum-rank-lean-sources.zip?download=1) · [LaTeX](one-cluster-minimum-rank/paper/main.tex) · [Figure](one-cluster-minimum-rank/paper/pairs.pdf)

[34 Lean modules](one-cluster-minimum-rank/code/Proofs/ClusterRank.lean) · [Square bound](one-cluster-minimum-rank/code/Proofs/OneClusterRank133.lean#L69) · [Circular case](one-cluster-minimum-rank/code/Proofs/OneClusterRank133.lean#L79) · [Replay log](one-cluster-minimum-rank/verification/replay.log)

### [Ordered pairs and a uniform cubic bound for minimum-rank words](ordered-pairs-rank-bounds/)

A set of reference states gives a certificate for the first compression of every compressible set of a given size. It uses the positive distances missing from the reference set. On a five-state example, the bound drops from six to five and a triple requires all five steps. For the global asymptotic bound see [the one-third reduction](one-third-rank-reduction/).

[Revised PDF · 13 pages](ordered-pairs-rank-bounds/paper/ordered-pairs-rank-bounds.pdf) · [v1 · 10.5281/zenodo.25242615](https://doi.org/10.5281/zenodo.25242615) · [v1 sources](https://zenodo.org/records/25242615/files/ordered-pairs-rank-bounds-lean-sources.zip?download=1) · [Hexagon 2612.02394v1](https://hexagonmath.org/abs/2612.02394v1) · [LaTeX](ordered-pairs-rank-bounds/paper/main.tex)

To compile the revised paper locally, keep [profile.pdf](ordered-pairs-rank-bounds/paper/profile.pdf) and [regions.pdf](ordered-pairs-rank-bounds/paper/regions.pdf) beside `main.tex`. The [paper directory](ordered-pairs-rank-bounds/paper/) and the Zenodo source archive include both figures.

[77 Lean modules](ordered-pairs-rank-bounds/code/Proofs/RankBounds.lean) · [Rank threshold](ordered-pairs-rank-bounds/code/Proofs/Rank114.lean#L55) · [Reset words](ordered-pairs-rank-bounds/code/Proofs/Rank114.lean#L84) · [Replay log](ordered-pairs-rank-bounds/verification/lean.log) · [Missing distances](ordered-pairs-rank-bounds/code/Proofs/MissingTimes.lean#L48) · [Sharp example](ordered-pairs-rank-bounds/code/Proofs/MissingTimes.lean#L120)

### [A monolith obstruction and sharp rank bounds for finite automata](monolith-ranks-and-radicals/)

A proper monolith obstructs simplicity of the complex augmentation algebra. An irreducible eight-state binary circular automaton has exactly the word ranks 1, 3 and 8. The paper also establishes sharp order bounds and studies radical products.

[PDF · 38 pages](monolith-ranks-and-radicals/paper/monolith-ranks-and-radicals.pdf) · [DOI 10.5281/zenodo.25242807](https://doi.org/10.5281/zenodo.25242807) · [Download source archive](https://zenodo.org/records/25242807/files/monolith-ranks-and-radicals-lean-sources.zip?download=1) · [Hexagon 2612.00308v2](https://hexagonmath.org/abs/2612.00308v2) · [LaTeX](monolith-ranks-and-radicals/paper/main.tex)

[52 Lean modules](monolith-ranks-and-radicals/code/Proofs/CircularAutomata.lean) · [Monolith obstruction](monolith-ranks-and-radicals/code/Proofs/ProperMonolith102.lean#L50) · [Eight-state witness](monolith-ranks-and-radicals/code/Proofs/EightIrreducible103.lean#L73) · [Replay log](monolith-ranks-and-radicals/verification/lean.log)

### [Avoiding a state by counting suffix images](avoiding-a-state/)

For N = n − |P| + 1, some word of length at most N(N + 1)/2 − min(2, N − 1) omits at least one member of P whenever this is possible. No connectivity or synchronization hypothesis is needed.

[PDF · 7 pages](avoiding-a-state/paper/avoiding-a-state.pdf) · [LaTeX](avoiding-a-state/paper/main.tex) · [Zenodo v2 · DOI 10.5281/zenodo.25337336](https://doi.org/10.5281/zenodo.25337336) · [Download source archive](https://zenodo.org/records/25337336/files/avoiding-a-state-lean-sources.zip?download=1) · [Hexagon · first version](https://hexagonmath.org/abs/2612.02734v1)

[20 Lean modules](avoiding-a-state/code/Proofs/AvoidingState.lean) · [Target set](avoiding-a-state/code/Proofs/Omit146.lean#L69) · [One state](avoiding-a-state/code/Proofs/Omit146.lean#L100) · [Replay log](avoiding-a-state/verification/lean.log) · [Finite checks](avoiding-a-state/checks/triangle.py)

### Earlier note · [A one-quarter bound for merging a specified state](merging-a-specified-state/)

The [consolidated paper](prescribed-state-merging/) incorporates this argument, improves the finite formula and supplies the subquadratic bound. The original note predates the [counterexample to a linear estimate](https://doi.org/10.5281/zenodo.25461657). This copy updates the references and retains the original proof.

[Revised PDF · 6 pages](merging-a-specified-state/paper/merging-a-specified-state.pdf) · [v1 · 10.5281/zenodo.25242883](https://doi.org/10.5281/zenodo.25242883) · [v1 sources](https://zenodo.org/records/25242883/files/merging-a-specified-state-lean-sources.zip?download=1) · [Hexagon 2612.02740v1](https://hexagonmath.org/abs/2612.02740v1) · [LaTeX](merging-a-specified-state/paper/main.tex)

[33 Lean modules](merging-a-specified-state/code/Proofs/MergingState.lean) · [One-quarter estimate](merging-a-specified-state/code/Proofs/Quarter113.lean#L88) · [Square-root estimate](merging-a-specified-state/code/Proofs/Quadratic113.lean#L95) · [Replay log](merging-a-specified-state/verification/lean.log)

## Checking a theorem

Use [elan](https://github.com/leanprover/elan) and Python 3.10 or later. From the paper directory of the 1 January 2027 preprint or any of the eleven preprints of 27, 28 or 31 December 2026, run

~~~sh
cd code
lake exe cache get
sh check.sh
~~~

These projects use Lean 4.35.0. The verifier rebuilds the dependency graph locally in an empty directory, checks the listed theorem types and their axiom dependencies, and calls LeanChecker’s `replayFromImports` for each module. Some earlier build logs reuse identical modules across projects. The Zenodo archives of 31 December 2026 and 1 January 2027 were rebuilt and replayed separately. To reproduce the independent finite tests for the five preprints of 28 December, the three of 31 December and the paper of 1 January, run `python3 -B verification/audit.py` from its paper directory. The GitHub and Zenodo archives preserve the individual Lean files. For the low-rank commutator paper of 31 December and the three largest submissions of 28 December, the Hexagon source packages group the proofs into fewer Lean files under `anc/`. Each grouped project was separately compiled and checked. For the binary avoidance construction, run `python3 -B verification/audit.py` from the paper directory to reproduce the 103 finite tests.

For the six earlier preprints, run the following from the selected paper directory.

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

For those six projects the verifier compiles the local modules into an empty temporary directory with warnings treated as errors. It checks the axiom reports for the indicated theorems and replays each local module with `leanchecker`. External packages use their pinned caches. Numerical suffixes in module and namespace names are internal proof identifiers.

Across all eighteen projects, 2,389 Lean module files represent 1,020 distinct sources after exact duplicates are removed. The three preprints of 31 December use 501 module files, of which 490 are distinct. The five preprints of 28 December use 1,144 module files, of which 539 are distinct. The three preprints of 27 December use 495 module files, of which 306 are distinct. For a map of the formalized statements, open the relevant article directory. Corollary 8 of the one-cluster paper is proved in the text. The monolith paper also contains classifications and equality constructions proved in the text, and the avoiding-word paper gives the running-time analysis in the text.

## Rebuilding the PDFs

For the 1 January 2027 preprint, use the same three-pass pdfLaTeX procedure as for the 31 December preprints with `SOURCE_DATE_EPOCH=1798804800`. Rebuilding the archived source reproduced the text, links and page images of all nine pages.

For each preprint of 31 December, run pdfLaTeX on `paper/main.tex` from its own paper folder three times with shell escapes disabled and `TZ=UTC FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1798725600`. The PDFs rebuilt from the public archives had identical text, links and page images under pdfTeX 1.40.29. The internal PDF file identifier can depend on the output directory.

For the five files revised on 29 December, run pdfLaTeX three times with shell escapes disabled, in the paper directory with the source filename `main.tex`. For matching PDF timestamps use `TZ=UTC FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1798531200`. The table below refers to the original archives.

### Original PDFs from 27 and 28 December

Each of these eight manuscripts has a self-contained `paper/main.tex`. Compile it three times with pdfLaTeX from its own folder. The public Zenodo sources reproduced all eight archived PDFs byte for byte with pdfTeX 1.40.29 (TeX Live 2026) and the following build timestamps. These are the timestamps embedded in the original PDFs. The DOI records give the publication dates.

| Directory | SOURCE_DATE_EPOCH |
| --- | ---: |
| `integer-three-query-codes` | 1798463618 |
| `high-minimum-rank` | 1798465894 |
| `transitive-permutation-rank` | 1798467895 |
| `bounded-cycle-rank` | 1798469225 |
| `fractional-mergers` | 1798474944 |
| `binary-state-avoidance` | 1798312070 |
| `prescribed-state-merging` | 1798313220 |
| `one-third-rank-reduction` | 1798313760 |

Run these commands from the repository root to check the binary avoidance preprint on a Unix system.

~~~sh
cd binary-state-avoidance/paper
export TZ=UTC FORCE_SOURCE_DATE=1 SOURCE_DATE_EPOCH=1798312070
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error main.tex || exit 1
done
cmp main.pdf binary-state-avoidance.pdf
~~~

Other TeX distributions can produce a different file hash. Hexagon recompiles the TeX independently and adds its identifier to the first page.

## Provenance

OpenAI Codex assisted with the research, proof development, formalization, computations and writing. The text was primarily AI-generated. For the 1 January 2027 preprint the author checked the problem and main theorem statement. The detailed proofs and Lean code for this paper have not been reviewed by a human. The following review statements concern the original December manuscripts. No human review is claimed for additions made on 29 December. For the three preprints of 31 December and the five of 28 December 2026 the author checked and understood the questions and main theorem statements. No human review is claimed for the detailed proofs or for secondary results added during preparation of the three preprints of 31 December. For the three preprints of 27 December 2026 the author reviewed the manuscripts, including their mathematical proofs. For the six earlier preprints the author reviewed the problems and main theorem statements. The Lean files have been checked by machine and have not been reviewed by a human. The repository includes kernel replay logs and separate finite checks.

## License

The original material is available under [CC BY 4.0](LICENSE). Please cite the individual preprint you use and credit Xinping Su.
