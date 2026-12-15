# Rank and compression in finite automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

Four related problems concern how a word changes the set of possible states of a deterministic automaton. Each directory is a self-contained Lean 4 project with its own copy of the necessary local modules. The projects share the same Lean and Mathlib versions.

### [Ordered pairs and a uniform cubic bound for minimum-rank words](ordered-pairs-rank-bounds/code/Proofs/RankBounds.lean)

A uniform leading coefficient of 12998/90000 for words reaching minimum rank, with a quadratic remainder. A separate estimate concerns the first compression of a subset.

### [A monolith obstruction and sharp rank bounds for finite automata](monolith-ranks-and-radicals/code/Proofs/CircularAutomata.lean)

A proper monolith rules out a simple complex augmentation algebra. A binary circular example is irreducible and has exactly the ranks 1, 3 and 8.

### [Avoiding a state by counting suffix images](avoiding-a-state/code/Proofs/AvoidingState.lean)

A shortest word omitting at least one point of an avoidable target set has a quadratic bound with leading coefficient 2(1 − ln 2).

### [A one-quarter bound for merging a specified state](merging-a-specified-state/code/Proofs/MergingState.lean)

In a strongly connected synchronizing automaton, one specified state merges with some other state in at most n²/4 + O(n^(5/3)) letters.

## Checking a theorem

From the selected paper directory, with [elan](https://github.com/leanprover/elan) and Python 3.10 or later installed, run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The verifier compiles the local modules into an empty temporary directory with warnings treated as errors. It checks the axiom reports for the indicated theorems and replays each local module with `leanchecker`. External packages use their pinned caches. Numerical suffixes in module and namespace names are internal proof identifiers.

The bounds here leave the general quadratic Černý conjecture open. Each article explains which statements have accompanying formal proofs. OpenAI Codex assisted with the research, proof development, formalization, computations and writing.

## License

The original material is available under [CC BY 4.0](LICENSE). Please cite the individual preprint you use and credit Xinping Su.
