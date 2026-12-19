# Smooth concordance of 2-links in the 4-sphere

Can two smooth links of $m$ disjoint 2-spheres in $S^4$ fail to be smoothly concordant?

This Lean 4 project checks a **conditional negative answer** for every $m \ge 2$. It keeps the labels and parametrizations of both endpoints fixed. The embedded cylinders may change height in their interiors.

[Concordance note (PDF)](docs/TwoLink-Concordance.pdf) · [Ambient surgery note (PDF)](docs/TwoLink-Ambient-Surgery.pdf) · [Hypotheses and references](docs/README.md)

## What Lean checks

The main proof constructs a quotient of the link group and verifies Cochran's group conditions using two finite covers of coprime degrees. A separate theorem derives both assertions of Tursunbaev and Ignatev's Theorem 1.1. Their result is not assumed by the main proof.

| Result | Lean declaration | External inputs |
| --- | --- | --- |
| Strong parafree conjecture and normal covers of prescribed prime-power index | [`TwoLink.Algebra.theorem_1_1`](TwoLink/ParafreeProof/Dimension.lean) | 1–2 |
| Disjoint smooth 3-ball fillings in $D^5$ | [`TwoLink.slice_of_published`](TwoLink/ParafreeProof/Slice.lean) | 1–4 |
| Concordance with the prescribed endpoints | [`TwoLink.concordant_of_published`](TwoLink/ParafreeProof/Slice.lean) | 1–5 |
| No counterexample to the original question | [`TwoLink.not_problem_of_published`](TwoLink/ParafreeProof/Slice.lean) | 1–5 |

The five inputs are explicit theorem parameters.

1. **Jaikin-Zapirain** supplies a universal Linnell division ring and the full-rank matrix comparison.
2. **Okun–Schreve** supplies simultaneous Novikov expansions in both signs of a character.
3. **`ComplementFacts`** supplies the properties of the fundamental group of the link complement.
4. **`CochranCriterion`** converts a suitable group quotient into disjoint, parametrized fillings with collars.
5. **`PunctureAndGlue`** turns two such fillings into a concordance.

The [ambient results](TwoLink/Ambient/) have separate geometric and homological hypotheses. The companion note also contains research arguments outside the Lean development.

## Build and inspect

Use Git and Lean's Elan toolchain manager. The project pins Lean and mathlib to **v4.37.1** in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json). Run these commands at the repository root.

```sh
lake exe cache get
lake build TwoLink
lake env lean checks/SliceDependencies.lean
lake env lean checks/AmbientDependencies.lean
```

The two checks print theorem signatures and axiom dependencies. Read both outputs together. `#check` shows the inputs listed above. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the audited theorems.

## Where to start

- [`TwoLink/Basic.lean`](TwoLink/Basic.lean) defines the links, smooth concordances and the parametrized and geometric questions.
- [`TwoLink/Reduction.lean`](TwoLink/Reduction.lean) defines the geometric inputs and two shorter literature-based deductions.
- [`TwoLink/ParafreeProof/Slice.lean`](TwoLink/ParafreeProof/Slice.lean) contains the main deduction. [`TwoLink/Covers.lean`](TwoLink/Covers.lean) proves the finite-presentation and homology consequences of the covers.
- [`TwoLink/Ambient/TheoremC.lean`](TwoLink/Ambient/TheoremC.lean) and [`TheoremD.lean`](TwoLink/Ambient/TheoremD.lean) state the conditional results for other four-manifolds.
- [`docs/src/`](docs/src/) contains both notes and their [rebuild instructions](docs/README.md#rebuilding-the-notes).

Use `import TwoLink` for the full library or `import TwoLink.Basic` for the original question alone.
