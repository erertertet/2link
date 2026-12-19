# Every smooth 2-link in $S^4$ is slice

**Main theorem.** Let $L$ be a smooth link of $m \ge 2$ two-spheres in $S^4$. Its components bound pairwise disjoint, smoothly embedded 3-balls in $D^5$ with the prescribed boundary parametrizations.

**Formalization status.** Lean proves this statement from [four explicit inputs](#external-inputs). The [main theorem in Lean](TwoLink/ParafreeProof/Slice.lean) is `TwoLink.every_two_link_is_slice`.

```lean
theorem every_two_link_is_slice
    (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)
    (top : ComplementFacts) (cochran : CochranCriterion)
    {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L := by
  obtain ⟨x, hG⟩ := top m hm L
  exact cochran m hm L x (PrimeQuotient (L.LinkGroup x)) (primeProjection _)
    (primeProjection_surjective _) (prime_slicing_group jz os hm hG)
```

The [definition of `SmoothlySlice`](TwoLink/Reduction.lean) requires each filling to agree with the given sphere embedding on a radial collar of the boundary.

## Proof roadmap

Cochran's criterion reduces sliceness to finding a suitable quotient of the link group. The main work is to construct that quotient and prove it has the required homology.

1. **Start with the complement.** Let $G = \pi_1(S^4 \setminus L)$. This group is finitely generated and $H_2(G;\mathbb Z)=0$. The meridians normally generate $G$ and give a basis of its abelianization $\mathbb Z^m$.
2. **[Construct one quotient for all primes](TwoLink/PrimeQuotient.lean).** For a prime $p$, let $K_p$ be the intersection of the kernels of all maps from $G$ to finite $p$-groups. Lean proves that $K_p$ is independent of $p$ under the hypotheses above. Set $P=G/K_2$.
3. **[Build two finite covers](TwoLink/ParafreeProof/Cover.lean).** For each of $p=2$ and $p=3$, Fox derivatives and Novikov expansions give a normal subgroup $W_p$ of $p$-power index in $P$. Each $W_p$ maps onto $\mathbb Z$ with free kernel. A [basis adapted to the cyclic action](TwoLink/ShiftBasis.lean) gives a finite presentation even when the kernel has infinite rank.
4. **[Descend to the quotient](TwoLink/Covers.lean).** Finite presentation passes from $W_2$ to $P$. The [homology calculations](TwoLink/ShiftHomology.lean) on both covers and [transfer](TwoLink/Transfer.lean) show that each index annihilates all three groups below. The indices are coprime, so the groups vanish.

   $$H_2(P;\mathbb Z), \qquad H_3(P;\mathbb Z/2), \qquad H_4(P;\mathbb Z).$$

5. **[Apply Cochran's criterion](TwoLink/ParafreeProof/Slice.lean).** The quotient retains the normal generators and the abelianization. Together with step 4, this gives the group conditions needed to fill $L$.

The group argument builds on [Tursunbaev and Ignatev, §§3–4](https://arxiv.org/pdf/2612.22867v1#page=3). Lean also [derives their Theorem 1.1](TwoLink/ParafreeProof/Dimension.lean) from the two algebraic inputs below. The slicing proof uses the cover construction directly.

## External inputs

| Lean hypothesis | What it supplies | Reference |
| --- | --- | --- |
| [`ComplementFacts`](TwoLink/Reduction.lean) | Finite generation and the meridian and homology facts in step 1 | [Complement argument, §1](docs/TwoLink-Concordance.pdf#page=2) and [Hatcher, Corollary 3.45](https://eclass.uoa.gr/modules/document/file.php/MATH707/Algebraic%20Topology%20A.%20Hatcher.pdf#page=264) |
| [`Published.JaikinZapirain`](TwoLink/ParafreeProof/Linnell.lean) | A universal division ring and a rank comparison that lifts invertibility from the augmentation | [Jaikin-Zapirain, Corollary 1.3](https://link.springer.com/article/10.1007/s00029-021-00691-w) |
| [`Published.OkunSchreve`](TwoLink/ParafreeProof/Restriction.lean) | Simultaneous Novikov expansions for both signs of one character at a finite stage of the chosen subgroup chain | [Okun and Schreve, claim in the proof of Theorem 7.1](https://arxiv.org/pdf/2403.16102v3#page=14) |
| [`CochranCriterion`](TwoLink/Reduction.lean) | Disjoint smooth fillings from a suitable group epimorphism, with the parametrizations and collars used in Lean | [Cochran, §2 and Theorem 3.6](https://doi.org/10.1090/S0002-9947-1984-0748845-8) and [collar construction, §3](docs/TwoLink-Concordance.pdf#page=3) |

## Concordance corollary

Any two such links with the same number of components are smoothly concordant, with both endpoint maps fixed. [`TwoLink.any_two_links_are_concordant`](TwoLink/ParafreeProof/Slice.lean) uses one additional input, [`PunctureAndGlue`](TwoLink/Reduction.lean). The [construction in §3](docs/TwoLink-Concordance.pdf#page=3) punctures the two families of fillings and joins the resulting cylinders along a common parametrized unlink.

## Future work

The goal is to replace each external hypothesis with a Lean proof.

- [ ] Derive `ComplementFacts` from Alexander duality, van Kampen and the Hopf exact sequence.
- [ ] Prove the universal division ring and matrix rank comparison used in step 3.
- [ ] Formalize the simultaneous Novikov expansion argument for the chosen subgroup chain.
- [ ] Formalize Cochran's slicing criterion and the smooth collar construction.
- [ ] For concordance, construct the common inner ball and glue the punctured fillings.

## Check the proof

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The project pins Lean and mathlib to v4.37.1.

```sh
lake exe cache get
lake build TwoLink
lake env lean checks/SliceDependencies.lean
```

The [audit](checks/SliceDependencies.lean) prints the theorem signatures and their axiom dependencies. The four external inputs appear in the signature of the slicing theorem. Its proof term uses only `propext`, `Classical.choice` and `Quot.sound`.
