# Notes and proof dependencies

| Note | Scope | Source |
| --- | --- | --- |
| [Cochran’s parafree quotient and the sliceness of 2-links in the 4-sphere](slicing-2-links.pdf) | Draft applying the proposed theorem of Tursunbaev and Ignatev to Cochran’s criterion, with a comparison to the Lean proof | [slicing-2-links.tex](../latex/slicing-2-links.tex) |
| [Smooth concordance of 2-links in the 4-sphere](TwoLink-Concordance.pdf) | Two short literature-based arguments, a group-theoretic appendix and a summary of the Lean proof on page 10 | [Concordance.typ](src/Concordance.typ) |
| [Ambient surgery and sliceness of sphere links](TwoLink-Ambient-Surgery.pdf) | Ambient surgery and sphere links in other smooth four-manifolds | [AmbientSurgery.typ](src/AmbientSurgery.typ) |

## The main proof for the 4-sphere

[Theorem.lean](../TwoLink/Theorem.lean) proves `TwoLink.every_two_link_is_slice` and `TwoLink.any_two_links_are_concordant` for every finite number of components $m \ge 2$. The [signature checks](../checks/SliceDependencies.lean) require both results with no mathematical inputs beyond the links and the bound on $m$. The [kernel replay](../checks/Replay.lean) follows their dependencies through the project and mathlib. The earlier conditional versions have the suffix `_of_inputs`.

### 1. Division rings and matrix invertibility

The slicing proof uses a special feature of its quotient $P$. Finite $p$-groups separate points of $P$ for every prime $p$. This gives a [bi-invariant order](../TwoLink/External/UniversalOrder.lean) on $P$. The [ordered series construction](../TwoLink/External/UniversalSeries.lean) then provides a Linnell division ring over each prime field. [Augmentation.invertible](../TwoLink/External/UniversalMatrix.lean) uses a Novikov expansion of a normalized left kernel vector and the regular representation of a finite $p$-group to prove invertibility. A second use of expansion gives the inverse matrix rows. The two applications may choose different levels of the tower.

[`Published.JaikinZapirain`](../TwoLink/ParafreeProof/Linnell.lean) states the existence of a universal Linnell division ring for a finitely generated RFRS group over a prime field. The original [rank comparison argument](../TwoLink/ParafreeProof/Inputs.lean) and the separate [dimension theorem](../TwoLink/ParafreeProof/Dimension.lean) retain this hypothesis. The main slicing proof uses the direct matrix argument.

The reference is Andrei Jaikin-Zapirain, [*The universality of Hughes-free division rings*](https://link.springer.com/article/10.1007/s00029-021-00691-w), Corollary 1.3. For the formulation using Linnell independence, see Okun and Schreve, §3.

### 2. Simultaneous Novikov expansions

[`Published.OkunSchreve`](../TwoLink/ParafreeProof/Restriction.lean) takes a finite family of division-ring elements. It requests a subgroup from the given RFRS chain and an integral character for which the coefficients admit expansions in both directions. The choice from that chain matters for the prime-power indices. The formalization records the coefficient laws it uses in [Expansion.lean](../TwoLink/ParafreeProof/Expansion.lean). Lean then proves the passage to inverse matrix rows.

The [ordered-ring reduction](../TwoLink/External/Novikov.lean) proves the finite-family and two-sign conclusions from `Ordered.InvariantRings`. It proves exhaustion from local leading-coefficient laws, uses finite Ore denominators to control the support, and approximates the required comparisons by one integral character. Lean also constructs the [invariant rings](../TwoLink/External/OSInvariant.lean) for a refining filtration with abelian factors and [proves exhaustion](../TwoLink/External/OSTower.lean). The [finite-index projection](../TwoLink/External/OSProjection.lean) and [integral characters](../TwoLink/External/OSFlag.lean) give the [iterated expansion](../TwoLink/External/OSIterated.lean) in both orders. These furnish the [full theorem](../TwoLink/External/OSProof.lean) for the given RFRS chain.

The reference is Boris Okun and Kevin Schreve, [*Orders and fibering*](https://ems.press/journals/ggd/articles/14298615), specifically the [claim and its proof in Theorem 7.1](https://arxiv.org/pdf/2403.16102v3#page=14).

### 3. Topology of the complement

[`ComplementFacts`](../TwoLink/Reduction.lean) supplies a basepoint and a [`Meridional`](../TwoLink/SlicingGroup.lean) group for the actual link complement. Its fundamental group $G$ is finitely generated. It has a normally generating $m$-tuple whose classes form an integral basis of the abelianization, and $H_2(G;\mathbb Z)=0$. The argument in §1 of the concordance note uses a compact exterior, Alexander duality, van Kampen and the Hopf exact sequence.

The [direct proof](../TwoLink/External/ComplementWinding.lean) of `complementFacts_of_product` assumes only product tubular neighborhoods. Lean constructs the [embedded normal plane bundle](../TwoLink/External/ComplementNormalTube.lean). Lean [orients the normal planes](../TwoLink/External/ComplementOriented.lean) and extends the resulting circle bundle over the complement by the radial direction. [Triviality on the ambient sphere](../TwoLink/External/CircleSphere.lean) gives the required [product neighborhood](../TwoLink/External/ComplementProduct.lean). Given a product tube, Lean constructs a [compact core](../TwoLink/External/ComplementTube.lean), proves [path connectivity](../TwoLink/External/ComplementConnected.lean) and [finite generation](../TwoLink/External/ComplementFinite.lean), and obtains normal generators by [van Kampen extension](../TwoLink/External/VKExtension.lean).

For the homology calculation Lean proves [local degree-two vanishing on the ambient sphere](../TwoLink/External/SphereCochain.lean) by subdividing homotopies in its two charts. The punctured tubes have infinite cyclic fundamental groups. Every [central extension arising from a bar cocycle](../TwoLink/External/LocalCentral.lean) admits a lift of the transport on each punctured tube. [Descent](../TwoLink/External/LocalDescent.lean) gives a global lift on the complement and hence [integral second homology vanishing](../TwoLink/External/ComplementSecond.lean) for its group. The same descent argument realizes independent integral winding numbers. Together with normal generation and Hopficity this proves that the chosen generators give an integral basis.

### 4. From the quotient to slice disks

[`CochranCriterion`](../TwoLink/Reduction.lean) uses the epimorphism case of Tim Cochran, *Slice links in* $S^4$, §2 and Theorem 3.6. The input includes parametrizations and radial collars for the smooth fillings. The group quotient and the checks of [`SlicingGroup`](../TwoLink/SlicingGroup.lean) are internal to the Lean proof. They include finite presentation, normal generation, abelianization and the vanishing of $H_2(P;\mathbb Z)$, $H_3(P;\mathbb Z/2)$ and $H_4(P;\mathbb Z)$.

The main proof constructs fillings for the prime projection directly. It first works with a simply connected smooth cobordism between two copies of the four-sphere, a stable frame on its interior and a map on the exterior of its marked fibres. The [surgery argument](../TwoLink/External/SurgeryConclusion.lean) applies once those fibres are balls.

#### Constructing and resolving the fibres

Lean constructs a [classifying map](../TwoLink/External/MilnorClassify.lean) and attaches meridian disks. [Simple connectivity](../TwoLink/External/MeridianGroup.lean), [homology vanishing](../TwoLink/External/MeridianHomology.lean) and [extension over the ball](../TwoLink/External/MeridianExtend.lean) lead to [smooth regular fibres](../TwoLink/External/MeridianTrace.lean). A [local modification](../TwoLink/External/ConnectTrace.lean) joins components of each fibre. [Puncturing away from those fibres](../TwoLink/External/MeridianHollow.lean) gives the cobordism.

Suppose the link is not slice. The [obstruction argument](../TwoLink/External/FibreObstruction.lean) supplies a connected fibre that cannot be turned into a ball while preserving the other domains and the marking. A [framing calculation](../TwoLink/External/SpinSite.lean) permits at least one of two adjacent framings on any chosen surgery circle. [Realizing the surgery](../TwoLink/External/FibreStep.lean) must preserve the obstruction for at least one choice.

Choose an obstructed connected fibre and a [Morse height](../TwoLink/External/MorseRim.lean) minimizing the number of critical points. A [single critical point](../TwoLink/External/MorseBall.lean) already gives a ball. Otherwise, [sorting the handles](../TwoLink/External/MorseSorting.lean) and [cancelling extra extrema](../TwoLink/External/MorseCancel01.lean) give an [adjacent pair of indices 1 and 2](../TwoLink/External/PeakStart.lean). On an intermediate regular surface, the belt circle and attaching circle are nonseparating and transverse.

Among all such marked pairs at the minimum, choose one with least [intersection rank](../TwoLink/External/PeakReduction.lean). For $n$ intersection points the rank is $0$ at $n=1$, $1$ at $n=0$, and $n$ for $n>1$. A [single crossing](../TwoLink/External/MorseCancel12.lean) permits cancellation, contradicting the first minimum. In every other case the [curve argument](../TwoLink/External/CurveReduction.lean) supplies one surgery circle that works for both possible framings.

- In the [twisted framing](../TwoLink/External/PeakTwisted.lean), the critical points persist. The attaching circle undergoes a Dehn twist that lowers the rank.
- In the [level framing](../TwoLink/External/PeakRound.lean), a new two-handle and a new one-handle appear. The new one-handle cancels the old two-handle, leaving a lower pair with smaller rank.

[Minimization](../TwoLink/External/PeakDescent.lean) now rules out any such obstruction. [Finite induction](../TwoLink/External/FibreParam.lean) produces all the balls while allowing a diffeomorphism of each boundary sphere. After the construction below, [a collar argument](../TwoLink/External/ParamSlice.lean) recovers the prescribed parametrizations.

#### From a marked filling to the standard five-ball

1. [Exterior connectivity and finite generation](../TwoLink/External/ExteriorConnected.lean) use local product charts and a compact core. The bottom map makes the extended homomorphism surjective. Its kernel is finitely normally generated because the quotient is finitely presented. [Circle surgeries](../TwoLink/External/SurgeryFinite.lean) kill precisely that kernel and preserve the filling.
2. The [relative Thom argument](../TwoLink/External/Thom.lean) lifts each ambient second homology class to the exterior. The [Hopf kernel theorem](../TwoLink/External/HurHopf.lean), [smooth general position](../TwoLink/External/GPOutside.lean) and the framing give a [sphere with a tube](../TwoLink/External/SurgeryLift.lean) representing the class.
3. [The geometric surgery](../TwoLink/External/SurgeryMiddle.lean) interchanges the factors of the common $S^2\times S^2$ shell. [Isotropy](../TwoLink/External/CrossIsotropic.lean) follows from the alternating diagonal class. [Cap products](../TwoLink/External/SingularCapFree.lean) give the meridian equation for every integral functional. The [integral descent](../TwoLink/External/SurgeryReduction.lean) therefore terminates, preserving the marking and killing the second homology of the cobordism.
4. [Capping](../TwoLink/External/CapEndsProof.lean) gives a closed simply connected smooth five-manifold with zero second homology. [Engulfing points, arcs and two-dimensional plates](../TwoLink/External/EngulfSweepFinish.lean) gives a [chart off a point of the outgoing end](../TwoLink/External/EngulfConclusion.lean). The [disk construction](../TwoLink/External/UncapSlice.lean) uses that chart to obtain smooth fillings with the original boundary parametrizations and a radial collar.

### 5. From slice disks to concordance

Lean proves [`PunctureAndGlue`](../TwoLink/External/PunctureBody.lean), which says that two slice links admit a concordance with their specified endpoint maps. Section 3 of the concordance note describes the shared parametrized unlink, the inner ball and the gluing along collars. This step is needed only for concordance.

The [angular projection](../TwoLink/External/PunctureAngular.lean) separates the centers of the disks. The proof matches their germs, adjusts the [radial depth](../TwoLink/External/PunctureDepth.lean), and [reparametrizes the disks](../TwoLink/External/PunctureTrim.lean) away from the boundary before using the inner ball. Lean proves [relative disk extension](../TwoLink/External/DiskLinear.lean) by extending small deformations, reducing a chart to its derivative and factoring positive-determinant matrices. The formal statement only requires the seam link to be fixed ahead of the two fillings. Lean transports the disks to round coordinates, proves [the interior immersion normal form](../TwoLink/External/NormalForm.lean), [punctures the fillings](../TwoLink/External/Polar.lean), and [glues the cylinders](../TwoLink/External/Glue.lean) with the prescribed endpoints.

## Other routes and ambient manifolds

The two short arguments in [Reduction.lean](../TwoLink/Reduction.lean) retain their own assumptions. The main route constructs [a common finite-$p$ residual quotient](../TwoLink/PrimeQuotient.lean) and proves the required [finite-cover consequences](../TwoLink/Covers.lean). It draws on [Tursunbaev and Ignatev, §§3–4](https://arxiv.org/pdf/2612.22867v1#page=3). The main route assumes none of their conclusions or the coherence results of Fisher and Sánchez-Peralta or Feighn and Handel.

[Theorem C](../TwoLink/Ambient/TheoremC.lean) treats componentwise nullhomologous links in a closed simply connected smooth four-manifold. The marked nilpotent test uses the maps induced by the chosen tuple of meridians. The proof takes `Geometry` and `HomologyFacts` as inputs. [Theorem D, definite case](../TwoLink/Ambient/TheoremD.lean) also requires the dimension theorem and surgery comparison data. The [group input](../TwoLink/ParafreeProof/Theorem.lean) for both follows from items 1 and 2 above. The [ambient audit](../checks/AmbientDependencies.lean) prints the precise statements.

## Rebuilding the paper draft

From the repository root, run pdfLaTeX twice to resolve the references and produce `latex/slicing-2-links.pdf`.

```sh
cd latex
pdflatex -halt-on-error slicing-2-links.tex
pdflatex -halt-on-error slicing-2-links.tex
```

The [vector figure](../latex/figures/puncture.pdf) is included. To redraw it, run [puncture.py](../latex/figures/puncture.py) with Python and ReportLab.

## Rebuilding the Typst notes

To rebuild the concordance and ambient surgery notes, use Typst 0.14.2 and Python 3.12 with the pinned Python packages. The typesetting uses Libertinus Serif, Source Sans 3 and DejaVu Sans Mono. Font substitution can change pagination.

From the repository root, run these commands in a Python virtual environment.

```sh
python -m pip install -r docs/src/requirements.txt
python docs/src/build.py
python docs/src/build_ambient.py
```

Each script uses a temporary directory and writes its final PDF to `docs/`. The Lean build is independent of the document tools.
