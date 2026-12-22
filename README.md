# Every smooth 2-link in $S^4$ is slice

**Main theorem.** For every $m \ge 2$, the components of an ordered smooth link of $m$ two-spheres in $S^4$ bound pairwise disjoint, smoothly embedded 3-balls in the standard $D^5$. The [definition of `SmoothlySlice`](TwoLink/Reduction.lean) requires each filling to extend the prescribed parametrization radially over a common collar.

The [two main results](TwoLink/Theorem.lean) and every theorem they rely on have been proved in Lean without `sorry` or `admit`. The [only axioms](checks/Replay.lean) used are the axiom of choice (`Classical.choice`), propositional extensionality (`propext`), and quotient soundness (`Quot.sound`).

```lean
theorem every_two_link_is_slice {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) :
    SmoothlySlice L := by
  by_contra hn
  obtain ⟨B,h,hk⟩ := FibreBody.blocked_of_not_slice hm hn
  exact FibreBody.Height.resolve (fun p => p.pair.cancel12) h hk
```

**Concordance.** Any two such links with the same number of components are smoothly concordant with the endpoint maps fixed.

```lean
theorem any_two_links_are_concordant {m : ℕ} (hm : 2 ≤ m) (L K : TwoLink m) :
    Concordant L K :=
  concordant_of_slice hm (every_two_link_is_slice hm L) (every_two_link_is_slice hm K)
```

The [concordance construction](TwoLink/External/PunctureBody.lean) punctures the fillings along a common parametrized unlink and glues the resulting cylinders. The [definition](TwoLink/Basic.lean) allows the height on each cylinder to have critical points.

**Paper draft** · [PDF](docs/slicing-2-links.pdf) · [LaTeX source](latex/slicing-2-links.tex)

In 1984, [Cochran](https://doi.org/10.1090/S0002-9947-1984-0748845-8) proposed a specific quotient of the link group and identified finite presentability as the main obstacle to applying his slicing criterion. The draft explains why the first assertion of Theorem 1.1 in [Tursunbaev and Ignatev’s December 2026 preprint](https://arxiv.org/pdf/2612.22867v1#page=1), if true, gives an immediate affirmative answer to Kirby Problem 4.40. The final page compares this deduction with the Lean proof, which establishes the required properties of the quotient directly.

## Proof roadmap

The proof constructs a quotient of the link group, realizes it by surgery on the filling exterior, then removes the second homology of the ambient cobordism.

1. **[Start with the complement](TwoLink/External/Complement.lean).** Let $G = \pi_1(S^4 \setminus L)$. This group is finitely generated and $H_2(G;\mathbb Z)=0$. The meridians normally generate $G$ and give a basis of its abelianization $\mathbb Z^m$.
2. **[Construct one quotient for all primes](TwoLink/PrimeQuotient.lean).** For a prime $p$, let $K_p$ be the intersection of the kernels of all maps from $G$ to finite $p$-groups. Lean proves that $K_p$ is independent of $p$ under the hypotheses above. Set $P=G/K_2$.
3. **Prove the Fox matrix is invertible.** Since finite $p$-groups separate points of $P$ for every prime $p$, Lean constructs a [bi-invariant order](TwoLink/External/UniversalOrder.lean) and a [Malcev–Neumann division ring](TwoLink/External/UniversalSeries.lean). A [matrix argument](TwoLink/External/UniversalMatrix.lean) uses the augmentation and a [Novikov expansion](TwoLink/External/OSProof.lean) of a hypothetical kernel vector to rule out singularity.
4. **[Build two finite covers](TwoLink/ParafreeProof/Cover.lean).** For each of $p=2$ and $p=3$, Fox derivatives and Novikov expansions give a normal subgroup $W_p$ of $p$-power index in $P$. Each $W_p$ maps onto $\mathbb Z$ with free kernel. A [basis adapted to the cyclic action](TwoLink/ShiftBasis.lean) gives a finite presentation even when the kernel has infinite rank.
5. **[Descend to the quotient](TwoLink/Covers.lean).** Finite presentation passes from $W_2$ to $P$. The [homology calculations](TwoLink/ShiftHomology.lean) on both covers and [transfer](TwoLink/Transfer.lean) show that each index annihilates all three groups below. The indices are coprime, so the groups vanish.

   $$H_2(P;\mathbb Z), \qquad H_3(P;\mathbb Z/2), \qquad H_4(P;\mathbb Z).$$

6. **[Construct the meridian fibres](TwoLink/External/MeridianTrace.lean).** Attach disks to the classifying space of $P$ along the meridians. Extend the map across the five-ball and take smooth regular inverse images of the disk centres, retaining the prescribed collars. [Join the components of each fibre](TwoLink/External/ConnectTrace.lean) and [remove a small ball](TwoLink/External/MeridianHollow.lean) away from the fibres.
7. **[Turn the fibres into balls](TwoLink/External/PeakDescent.lean).** If a connected fibre cannot be reduced to a ball, choose such a fibre and a Morse height with as few critical points as possible. An adjacent pair of handles of indices 1 and 2 gives two marked circles on a regular level. Minimize their intersection rank among these choices. A [single crossing](TwoLink/External/MorseCancel12.lean) permits cancellation. Otherwise, [one surgery circle](TwoLink/External/PeakReduction.lean) lowers the rank for either of the two possible framings. This contradicts minimality. The [framing argument](TwoLink/External/FibreStep.lean) preserves the other fibres, so the procedure applies successively to all components.
8. **[Correct the exterior group](TwoLink/External/SurgeryFinite.lean).** The exterior of such a filling is [path connected with finitely generated fundamental group](TwoLink/External/ExteriorConnected.lean). A [framed circle surgery](TwoLink/External/SurgeryCircleStep.lean) kills exactly the normal closure of one chosen element. Finite presentation of $P$ makes finitely many surgeries sufficient to obtain the required isomorphism with $P$.
9. **[Remove the second homology](TwoLink/External/SurgeryReduction.lean).** Every integral class has a [framed sphere representative](TwoLink/External/SurgeryLift.lean) away from the filling disks. The [intersection pairing](TwoLink/External/CrossIsotropic.lean) and [cap product](TwoLink/External/SingularCapFree.lean) control torsion and free rank under surgery. The process terminates with $H_2=0$.
10. **[Cap both ends](TwoLink/External/CapEndsProof.lean).** The result is a closed, simply connected smooth 5-manifold with $H_2=0$. [Engulfing](TwoLink/External/EngulfConclusion.lean) gives a smooth chart off a chosen point. [Straightening the cap and inverting the radial coordinate](TwoLink/External/UncapSlice.lean) then produces the required disks in $D^5$.

The proof initially allows a change of boundary parametrization when it identifies each fibre with a ball. A [collar construction](TwoLink/External/ParamSlice.lean) restores the original parametrizations.

## External inputs and references

We build on results already proved in Mathlib and formalize the remaining steps for the link and its chosen quotient. The table connects these steps to the literature. The [dependency notes](docs/README.md#the-main-proof-for-the-4-sphere) distinguish the direct proof from earlier conditional deductions.

| Step | Treatment in Lean | Background |
| --- | --- | --- |
| Division rings and matrix invertibility | [Direct construction for the prime quotient](TwoLink/External/UniversalMatrix.lean) | [Jaikin-Zapirain, Corollary 1.3](https://link.springer.com/article/10.1007/s00029-021-00691-w) gives a more general result |
| Two-sided Novikov expansions | [`Published.okunSchreve`](TwoLink/External/OSProof.lean) | [Okun and Schreve, proof of Theorem 7.1](https://arxiv.org/pdf/2403.16102v3#page=14) |
| Complement group and meridians | [`complementFacts`](TwoLink/External/Complement.lean) | [Complement argument, §1](docs/TwoLink-Concordance.pdf#page=2) |
| Passage from the quotient to slice disks | [Direct construction for the chosen quotient](TwoLink/External/FibreObstruction.lean) | [Cochran, §2 and Theorem 3.6](https://doi.org/10.1090/S0002-9947-1984-0748845-8) |
| Concordance from two fillings | [`concordant_of_slice`](TwoLink/External/PunctureBody.lean) | [Puncturing and gluing, §3](docs/TwoLink-Concordance.pdf#page=3) |

The [slicing quotient](TwoLink/Slice.lean) builds on the covering argument in [Tursunbaev and Ignatev, §§3–4](https://arxiv.org/pdf/2612.22867v1#page=3). Lean constructs the covers and proves the required finite presentation and homology statements directly.

## Contribution

Our contribution is to formalize the algebraic and geometric prerequisites for solving the 2-link sliceness problem and assemble them into a complete, machine-verified proof in Lean 4.

Building on Cochran’s approach to link sliceness and the recent work of Tursunbaev and Ignatev on the strong parafree conjecture, we establish the required group-theoretic properties of the link complement quotient, formalize the geometric surgery argument, and derive smooth concordance from sliceness.

The resulting proof is self-contained within Lean and Mathlib, with no additional axioms or unverified external mathematical assumptions.

## Follow-up work

We plan to expand the [draft](docs/slicing-2-links.pdf) and the [concordance notes](docs/TwoLink-Concordance.pdf) into a full account of the formal proof with **readability as the main priority**. Readers should be able to follow the entire proof without opening a Lean file. We will start with the geometric idea, explain why the surgery argument needs each property of the quotient, and illustrate the handle cancellations with diagrams.

We will also explain how the proof relates to earlier work and describe the techniques developed during formalization. Our goal is to make the argument independently accessible to researchers in geometric topology and group theory, including those unfamiliar with Lean.

## Check the proof

The project pins Lean and mathlib to v4.37.1. With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
lake build TwoLink
lake env lean checks/SliceDependencies.lean
lake env lean checks/ExternalDependencies.lean
lake env lean --run checks/Replay.lean
```

The [main audit](checks/SliceDependencies.lean) checks both theorem types and prints their axiom dependencies. The [intermediate audit](checks/ExternalDependencies.lean) covers the steps of the proof. The [replay check](checks/Replay.lean) collects the transitive dependencies of both theorems, rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`, and checks the proof terms again in an empty Lean kernel environment.
