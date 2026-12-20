# Every smooth 2-link in $S^4$ is slice

**Main theorem.** Let $L$ be a smooth link of $m \ge 2$ two-spheres in $S^4$. Its components bound pairwise disjoint, smoothly embedded 3-balls in $D^5$ with the prescribed boundary parametrizations.

**Formalization status.** The [Lean proof](TwoLink/External/EngulfConclusion.lean) is conditional on one construction. It needs disjoint 3-balls in a stably framed cobordism with a prescribed map on the fundamental group of their exterior. Lean has constructed disjoint smooth 3-manifolds there with the correct boundary and map. Their topology is the remaining issue.

```lean
theorem every_two_link_is_slice_of_initial
    (initial : ∀ {m : ℕ}, 2 ≤ m → ∀ L : TwoLink m, Nonempty (InitialFilling L))
    {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) : SmoothlySlice L :=
  every_two_link_is_slice_of_filling initial capChart hm L
```

The [definition of `SmoothlySlice`](TwoLink/Reduction.lean) requires each filling to agree with the given sphere embedding on a radial collar of the boundary.

## Proof roadmap

The proof constructs a quotient of the link group, realizes it by surgery on the filling exterior, then removes the second homology of the ambient cobordism.

1. **[Start with the complement](TwoLink/External/Complement.lean).** Let $G = \pi_1(S^4 \setminus L)$. This group is finitely generated and $H_2(G;\mathbb Z)=0$. The meridians normally generate $G$ and give a basis of its abelianization $\mathbb Z^m$.
2. **[Construct one quotient for all primes](TwoLink/PrimeQuotient.lean).** For a prime $p$, let $K_p$ be the intersection of the kernels of all maps from $G$ to finite $p$-groups. Lean proves that $K_p$ is independent of $p$ under the hypotheses above. Set $P=G/K_2$.
3. **Prove the Fox matrix is invertible.** Since finite $p$-groups separate points of $P$ for every prime $p$, Lean constructs a [bi-invariant order](TwoLink/External/UniversalOrder.lean) and a [Malcev–Neumann division ring](TwoLink/External/UniversalSeries.lean). A [matrix argument](TwoLink/External/UniversalMatrix.lean) uses the augmentation and a [Novikov expansion](TwoLink/External/OSProof.lean) of a hypothetical kernel vector to rule out singularity.
4. **[Build two finite covers](TwoLink/ParafreeProof/Cover.lean).** For each of $p=2$ and $p=3$, Fox derivatives and Novikov expansions give a normal subgroup $W_p$ of $p$-power index in $P$. Each $W_p$ maps onto $\mathbb Z$ with free kernel. A [basis adapted to the cyclic action](TwoLink/ShiftBasis.lean) gives a finite presentation even when the kernel has infinite rank.
5. **[Descend to the quotient](TwoLink/Covers.lean).** Finite presentation passes from $W_2$ to $P$. The [homology calculations](TwoLink/ShiftHomology.lean) on both covers and [transfer](TwoLink/Transfer.lean) show that each index annihilates all three groups below. The indices are coprime, so the groups vanish.

   $$H_2(P;\mathbb Z), \qquad H_3(P;\mathbb Z/2), \qquad H_4(P;\mathbb Z).$$

6. **[Construct the meridian fibres](TwoLink/External/MeridianTrace.lean).** Attach disks to the classifying space of $P$ along the meridians. Extend the resulting map across the five-ball. Take smooth regular inverse images of the disk centres, retaining the prescribed radial collars. [Remove a small ball](TwoLink/External/MeridianHollow.lean) away from all the fibres to obtain a framed cobordism.
7. **Obtain balls inside the cobordism (open in Lean).** The fibres can have extra closed components and nontrivial topology. The [tangential surgery calculation](TwoLink/External/MeridianSurgery.lean) describes how a compatible surgery changes one fibre and preserves the other fibres and the boundary data. A construction reducing all the fibres to balls is still needed.
8. **[Correct the exterior group](TwoLink/External/SurgeryFinite.lean).** The exterior of such a filling is [path connected with finitely generated fundamental group](TwoLink/External/ExteriorConnected.lean). A [framed circle surgery](TwoLink/External/SurgeryCircleStep.lean) kills exactly the normal closure of one chosen element. Finite presentation of $P$ makes finitely many surgeries sufficient to obtain the required isomorphism with $P$.
9. **[Remove the second homology](TwoLink/External/SurgeryReduction.lean).** Every integral class has a [framed sphere representative](TwoLink/External/SurgeryLift.lean) away from the filling disks. The [intersection pairing](TwoLink/External/CrossIsotropic.lean) and [cap product](TwoLink/External/SingularCapFree.lean) control torsion and free rank under surgery. The process terminates with $H_2=0$.
10. **[Cap both ends](TwoLink/External/CapEndsProof.lean).** The result is a closed, simply connected smooth 5-manifold with $H_2=0$. [Engulfing](TwoLink/External/EngulfConclusion.lean) gives a smooth chart off a chosen point. [Straightening the cap and inverting the radial coordinate](TwoLink/External/UncapSlice.lean) then produces the required disks in $D^5$.

The group argument builds on [Tursunbaev and Ignatev, §§3–4](https://arxiv.org/pdf/2612.22867v1#page=3). The slicing proof uses the cover construction directly. The [general rank comparison of Jaikin-Zapirain](docs/README.md#1-division-rings-and-matrix-invertibility) is no longer an input to this proof.

## External inputs

The remaining hypothesis is the existence of an [`InitialFilling`](TwoLink/External/SurgeryConclusion.lean) for each link. This gives collared disjoint balls in a simply connected cobordism from $S^4$ to $S^4$ with stably framed interior. The prime projection must extend across their exterior. At this stage the cobordism can have nonzero second homology.

The [meridian construction](TwoLink/External/MeridianRegular.lean) provides regular fibres for every link. The [marking argument](TwoLink/External/MeridianState.lean) proves that a parametrization of the resulting fibres by balls suffices to produce the required extension.

The [shorter deduction](TwoLink/Slice.lean) uses [Cochran's criterion](TwoLink/Reduction.lean) as a single hypothesis. See [Cochran, §2 and Theorem 3.6](https://doi.org/10.1090/S0002-9947-1984-0748845-8) and [the collar argument in the note](docs/TwoLink-Concordance.pdf#page=3). The proof above develops the surgery argument directly for the chosen quotient.

| Result | Lean proof | Background |
| --- | --- | --- |
| Complement group and meridians | [`complementFacts`](TwoLink/External/Complement.lean) | [Complement argument, §1](docs/TwoLink-Concordance.pdf#page=2) |
| Two-sided Novikov expansions | [`Published.okunSchreve`](TwoLink/External/OSProof.lean) | [Okun and Schreve, proof of Theorem 7.1](https://arxiv.org/pdf/2403.16102v3#page=14) |
| Slicing quotient | [`exists_slicing_quotient`](TwoLink/Slice.lean) | [Group-theoretic construction, §§3–4](https://arxiv.org/pdf/2612.22867v1#page=3) |
| Concordance from two fillings | [`concordant_of_slice`](TwoLink/External/PunctureBody.lean) | [Puncturing and gluing, §3](docs/TwoLink-Concordance.pdf#page=3) |

## Concordance corollary

Any two such links with the same number of components are smoothly concordant, with both endpoint maps fixed. Lean proves [`TwoLink.concordant_of_slice`](TwoLink/External/PunctureBody.lean) directly from the two fillings. The [construction in §3](docs/TwoLink-Concordance.pdf#page=3) punctures both families of fillings and joins the resulting cylinders along a common parametrized unlink.

## Future work

Complete step 7, then remove the `initial` argument from the slicing and concordance theorems. The [dependency notes](docs/README.md#the-main-proof-for-the-4-sphere) describe the verified intermediate results.

## Check the proof

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The project pins Lean and mathlib to v4.37.1.

```sh
lake exe cache get
lake build TwoLink
lake env lean checks/SliceDependencies.lean
lake env lean checks/ExternalDependencies.lean
```

The [main audit](checks/SliceDependencies.lean) and [external input audit](checks/ExternalDependencies.lean) print theorem signatures and axiom dependencies. The assumptions appear as arguments in the signatures. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
