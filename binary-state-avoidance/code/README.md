# Polynomially superlinear state avoidance in binary synchronizing automata

Lean 4.35.0 · Xinping Su · [ORCID](https://orcid.org/0009-0000-5308-3012) · [CC BY 4.0](../LICENSE)

This directory includes all 30 local modules for this preprint. The pinned mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. The theorem entry points are

 - [Density166.lean](Density166.lean)
 - [TargetSize.lean](TargetSize.lean)
 - [TypicalSets.lean](TypicalSets.lean)

- `Cerny166.dense_avoidance`
- `Cerny166.exact_target_size`
- `Cerny166.typical_avoidance`

## Reproduce

Install Elan, Git and Python 3.9 or later. From this directory, run

```sh
lake exe cache get
sh check.sh
```

The first invocation needs network access for the locked dependencies. The verifier builds the project in an empty temporary directory, with warnings treated as errors. It prints the theorem types, checks their axiom dependencies and replays every local module using LeanChecker's `replayFromImports`. The verifier calls this function directly on the explicit module list to avoid searching all external library files repeatedly. External libraries are trusted imports. Ordinary `lake build` is also supported.
