# Notes and proof dependencies

| Note | Scope | Source |
| --- | --- | --- |
| [Smooth concordance of 2-links in the 4-sphere](TwoLink-Concordance.pdf) | Two short literature-based arguments, a group-theoretic appendix and a summary of the Lean proof on page 10 | [Concordance.typ](src/Concordance.typ) |
| [Ambient surgery and sliceness of sphere links](TwoLink-Ambient-Surgery.pdf) | Ambient surgery and sphere links in other smooth four-manifolds | [AmbientSurgery.typ](src/AmbientSurgery.typ) |

## The main proof for the 4-sphere

[Slice.lean](../TwoLink/ParafreeProof/Slice.lean) contains the final implications. Each input is a proposition passed to the theorem. The correspondence between these propositions and the literature is part of the mathematical review.

### 1. Universal division rings

[`Published.JaikinZapirain`](../TwoLink/ParafreeProof/Linnell.lean) states the existence of a universal Linnell division ring for a finitely generated RFRS group over a prime field. The formalization uses the square, full-rank case of the rank comparison. It applies the comparison to a matrix whose augmentation is the identity.

The reference is Andrei Jaikin-Zapirain, [*The universality of Hughes-free division rings*](https://link.springer.com/article/10.1007/s00029-021-00691-w), Corollary 1.3. For the formulation using Linnell independence, see Okun and Schreve, §3.

### 2. Simultaneous Novikov expansions

[`Published.OkunSchreve`](../TwoLink/ParafreeProof/Restriction.lean) takes a finite family of division-ring elements. It requests a subgroup from the given RFRS chain and an integral character for which the coefficients admit expansions in both directions. The choice from that chain matters for the prime-power indices. The formalization records the coefficient laws it uses in [Expansion.lean](../TwoLink/ParafreeProof/Expansion.lean). Lean then proves the passage to inverse matrix rows.

The reference is Boris Okun and Kevin Schreve, [*Orders and fibering*](https://ems.press/journals/ggd/articles/14298615), specifically the [claim and its proof in Theorem 7.1](https://arxiv.org/pdf/2403.16102v3#page=14).

### 3. Topology of the complement

[`ComplementFacts`](../TwoLink/Reduction.lean) supplies a basepoint and a [`Meridional`](../TwoLink/SlicingGroup.lean) group for the actual link complement. Its fundamental group $G$ is finitely generated. It has a normally generating $m$-tuple whose classes form an integral basis of the abelianization, and $H_2(G;\mathbb Z)=0$. The argument in §1 of the concordance note uses a compact exterior, Alexander duality, van Kampen and the Hopf exact sequence.

### 4. From the quotient to slice disks

[`CochranCriterion`](../TwoLink/Reduction.lean) uses the epimorphism case of Tim Cochran, *Slice links in* $S^4$, §2 and Theorem 3.6. The input includes parametrizations and radial collars for the smooth fillings. The group quotient and the checks of [`SlicingGroup`](../TwoLink/SlicingGroup.lean) are internal to the Lean proof. They include finite presentation, normal generation, abelianization and the vanishing of $H_2(P;\mathbb Z)$, $H_3(P;\mathbb Z/2)$ and $H_4(P;\mathbb Z)$.

### 5. From slice disks to concordance

[`PunctureAndGlue`](../TwoLink/Reduction.lean) assumes that two slice links admit a concordance with their specified endpoint maps. Section 3 of the concordance note describes the shared parametrized unlink, the inner ball and the gluing along collars. This step is needed only for concordance.

## Other routes and ambient manifolds

The two short arguments in [Reduction.lean](../TwoLink/Reduction.lean) retain their own assumptions. The main route constructs [a common finite-$p$ residual quotient](../TwoLink/PrimeQuotient.lean) and proves the required [finite-cover consequences](../TwoLink/Covers.lean). It draws on [Tursunbaev and Ignatev, §§3–4](https://arxiv.org/pdf/2612.22867v1#page=3). The main route assumes none of their conclusions or the coherence results of Fisher and Sánchez-Peralta or Feighn and Handel.

[Theorem C](../TwoLink/Ambient/TheoremC.lean) treats componentwise nullhomologous links in a closed simply connected smooth four-manifold. The marked nilpotent test uses the maps induced by the chosen tuple of meridians. The proof takes `Geometry` and `HomologyFacts` as inputs. [Theorem D, definite case](../TwoLink/Ambient/TheoremD.lean) also requires the dimension theorem and surgery comparison data. The [group input](../TwoLink/ParafreeProof/Theorem.lean) for both follows from items 1 and 2 above. The [ambient audit](../checks/AmbientDependencies.lean) prints the precise statements.

## Rebuilding the notes

The checked-in PDFs can be read directly. To rebuild them, use Typst 0.14.2 and Python 3.12 with the pinned Python packages. The typesetting uses Libertinus Serif, Source Sans 3 and DejaVu Sans Mono. Font substitution can change pagination.

From the repository root, run these commands in a Python virtual environment.

```sh
python -m pip install -r docs/src/requirements.txt
python docs/src/build.py
python docs/src/build_ambient.py
```

Each script uses a temporary directory and writes its final PDF to `docs/`. The Lean build is independent of the document tools.
