# The minimum-rank conjecture for one-cluster automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

[Read the eight-page preprint](paper/one-cluster-minimum-rank.pdf) · [LaTeX](paper/main.tex) · [Figure](paper/pairs.pdf) · [Lean entry point](code/Proofs/ClusterRank.lean) · [Kernel replay](verification/replay.log)

How many letters does it take to reach the smallest possible image of a finite automaton? Let n be the number of states and r the minimum image size over **all** words. If a single letter has exactly one directed cycle, the paper proves the bound (n − r)² without assuming strong connectivity or synchronization. With a cyclic permutation letter and r < n, the sharper upper bound is (n − r)² − r(r − 1)/2. The result concerns the minimum rank. An intermediate target rank requires a different analysis.

When the first j outputs have received as many origins as possible, every remaining singleton has all its mergeable partners in the remaining set of origins. The proof uses this closure to reach a fresh fibre in at most j permutation steps, then applies a characteristic-polynomial argument to shorten each enlargement.

## Comparison

Page 2 compares the word-length bounds of [Carpi and D’Alessandro, Proposition 6](https://arxiv.org/pdf/1111.5467#page=13) and [Kari, Ryzhikov and Varonka, Theorem 3](https://doi.org/10.1007/978-3-030-24886-4_5) under the relevant hypotheses. The case r = 1 recovers the reset bound for the cycle setting studied by Dubuc and [Zhu](https://arxiv.org/abs/2607.19675). The unrestricted minimum-rank conjecture remains open in this work.

## Verification guide

The state set is finite and nonempty. Each letter acts by a total map. The empty list is a word of length zero. The single-cycle condition states that any two forward orbits meet, possibly after different numbers of steps.

| Statement | Source |
| --- | --- |
| Theorem 1, square and refined bounds | [OneClusterRank133](code/Proofs/OneClusterRank133.lean#L54) |
| Lemmas 4–5, partners and steering | [Residual132](code/Proofs/Residual132.lean#L92) and [Steer132](code/Proofs/Steer132.lean#L79) |
| Theorem 6, transferring a growth bound | [Bill132](code/Proofs/Bill132.lean#L55) |
| Lemma 7, shortening a rational observation | [Observation133](code/Proofs/Observation133.lean#L70) |
| Corollary 8, regular clusters | Paper proof in Section 5, using [Thompson’s argument](https://hexagonmath.org/pdf/2611.01512v2#page=8). This corollary lies outside the Lean formalization. |

The project pins Lean 4.35.0 and Mathlib. With elan, Python 3.10 or later and access to the package cache, run the following commands from this directory.

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
cd ..
python3 -B checks/one_cluster.py
python3 -B checks/twice.py
```

The verifier rebuilds all 34 local modules in an empty directory, treats warnings as errors and replays their declarations using leanchecker. The package dependencies come from cache. The monitored declarations use only propext, Classical.choice and Quot.sound. The [build log](verification/lake-build.log) and [replay log](verification/replay.log) record the release checks.

The [first enumeration](verification/one_cluster.log) checks all binary one-cluster automata up to five states with repeated isomorphic representatives, 400 structured samples and three explicit examples. The [second enumeration](verification/twice.log) tests the family with a cycle on pairs and one additional letter for at most eight pairs. These are independent finite checks.

To typeset the paper, keep main.tex and pairs.pdf together in paper/ and run pdfLaTeX twice, or run Tectonic. [diagram.py](paper/diagram.py) can regenerate the vector figure with ReportLab. The source archive includes the figure.

## Authorship and license

OpenAI Codex assisted with the mathematics, Lean formalization, checks and writing, and generated most of the text. The human author checked and understood the problem and the statements of the main theorems. The detailed proofs and Lean source have not been checked by a human.

The original materials are available under [CC BY 4.0](LICENSE).
