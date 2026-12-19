module

public import TwoLink.Ambient.Circles

/-!
# Proposition 4.1 and Theorem C

The implications separate textbook topology, geometric constructions, and
the parafree input. No statement of sliceness is a field of an input.
The nilpotent test may use any basis on abelianization, even if it is not
the normally generating meridian tuple used in the construction.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra

variable {m : ℕ} {G P : Type} [Group G] [Group P]

theorem normal_composite {μ : Fin m → G} (hμ : Subgroup.normalClosure (Set.range μ) = ⊤)
    {φ : G →* P} (hφ : Subgroup.normalClosure (Set.range φ) = ⊤) :
    Subgroup.normalClosure (Set.range (φ ∘ μ)) = ⊤ := by
  let N := Subgroup.normalClosure (Set.range (φ ∘ μ))
  have h : ⊤ ≤ N.comap φ := by
    rw [← hμ]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_normalClosure (show φ (μ i) ∈ Set.range (φ ∘ μ) from ⟨i,rfl⟩)
  apply top_unique
  rw [← hφ]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,rfl⟩
  exact h (show x ∈ ⊤ from trivial)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {L : Link X m} {x : L.Exterior} {μ : Fin m → L.GroupAt x}

/-- Geometric inputs at a particular link. The marked trace, its
regular fibers, the two local circle moves and gluing are spelled out
in Bordism.Construction. LocalGeometry is the separate one-sphere input. -/
structure SurgeryData (L : Link X m) (x : L.Exterior) where
  meridians : Fin m → L.GroupAt x
  mark : Marking meridians
  localMoves : LocalGeometry L x
  ends : Cobordism.EndTheory X
  trace : ∀ (P : Type) [Group P] (φ : L.GroupAt x →* P),
    Target meridians φ → Nonempty (Bordism.Construction meridians φ)

/-- Proposition 4.1 for the marked tuple. The output records the group
and the map of the actual ball exterior, not just the existence of balls. -/
theorem SurgeryData.realize [SimplyConnectedSpace X] (d : SurgeryData L x)
    (hopf : HopfKernel) (hur : HurewiczTwo)
    {φ : L.GroupAt x →* P} (t : Target d.meridians φ) :
    ∃ B : L.Balls, Realizes B.bottom φ := by
  obtain ⟨c⟩ := d.trace _ _ t
  exact d.localMoves.correct hopf hur d.ends t d.mark.basis (c.initial t)

/-- General homomorphism version, without an epimorphism hypothesis. -/
theorem proposition4_1 [SimplyConnectedSpace X] (d : SurgeryData L x)
    (hopf : HopfKernel) (hur : HurewiczTwo) (φ : L.GroupAt x →* P)
    (hn : Subgroup.normalClosure (Set.range φ) = ⊤)
    (hb : Function.Bijective (Group.Abelianization.map φ)) (t : TargetGroup P) :
    ∃ B : L.Balls, Realizes B.bottom φ :=
  d.realize hopf hur ⟨t,normal_composite d.mark.normal hn,
    (basis_comp _ d.mark.basis).mpr hb⟩

/-- This branch is independent of general results on parafree groups. -/
theorem SurgeryData.slice_of_covers [SimplyConnectedSpace X] (d : SurgeryData L x)
    (hopf : HopfKernel) (hur : HurewiczTwo) [Group.FG (L.GroupAt x)]
    (c : CoverPair (ResidualQuotient (L.GroupAt x))) : L.Slice := by
  obtain ⟨B,_⟩ := d.realize hopf hur (d.mark.residualTarget (targetGroup_of_covers c))
  exact ⟨B⟩

/-- Sufficiency of the marked nilpotent condition. The quotient group is
chosen canonically, even if the tuple used in the test is changed. -/
theorem SurgeryData.slice_of_test [SimplyConnectedSpace X] (d : SurgeryData L x)
    (hopf : HopfKernel) (hur : HurewiczTwo) [Group.FG (L.GroupAt x)]
    (pf : ParafreeInput) (h : NilTest μ) : L.Slice := by
  obtain ⟨B,_⟩ := d.realize hopf hur (d.mark.residualTarget (pf m _ h.parafree))
  exact ⟨B⟩

/-- Classical homological facts, named separately for dependency audits. -/
structure HomologyFacts : Prop where
  hopf : Hopf
  kernel : HopfKernel
  one : HurewiczOne
  two : HurewiczTwo

/-- Geometric facts to be supplied on the class of closed simply connected
four-manifolds and componentwise nullhomologous sphere links. -/
structure Geometry (X : Type) [TopologicalSpace X] [ChartedSpace (E 4) X] : Prop where
  fg : ClosedFour X → ∀ {m : ℕ} (L : Link X m) (x : L.Exterior), Group.FG (L.GroupAt x)
  thom : ClosedFour X → ∀ {m : ℕ} {L : Link X m} (B : L.Balls), Nonempty (BallThom B)
  surgery : ClosedFour X → ∀ {m : ℕ} (L : Link X m), L.Null →
    ∀ x, Nonempty (SurgeryData L x)

/-- Theorem C. No vanishing of H₂ of the original link group is assumed. -/
theorem theoremC (a : ClosedFour X) (geo : Geometry X) (hom : HomologyFacts)
    (pf : ParafreeInput) (null : L.Null) (basis : AbelianBasis μ) :
    L.Slice ↔ NilTest μ := by
  let _ := a.simple
  let _ := geo.fg a L x
  constructor
  · exact fun h => h.nilTest hom.hopf hom.one (geo.thom a) basis
  · intro h
    obtain ⟨d⟩ := geo.surgery a L null x
    exact d.slice_of_test hom.kernel hom.two pf h

/-- In particular, the test with the marked meridians supplied by the
exterior construction. -/
theorem theoremC_marked (a : ClosedFour X) (geo : Geometry X) (hom : HomologyFacts)
    (pf : ParafreeInput) (null : L.Null) (x : L.Exterior) :
    ∃ μ : Fin m → L.GroupAt x, Marking μ ∧ (L.Slice ↔ NilTest μ) := by
  obtain ⟨d⟩ := geo.surgery a L null x
  exact ⟨d.meridians,d.mark,theoremC a geo hom pf null d.mark.basis⟩

/-- The spherical-class corollary, in a form that does not require
any group-theoretic assumption for the nilpotent conclusion. -/
theorem test_of_spherical [PathConnectedSpace L.Exterior] (hopf : Hopf)
    (sphere : SimplyConnectedSpace (Sphere 2)) (basis : AbelianBasis μ)
    (h : ∀ z : H₂ L.Exterior, ∃ (f : C(Sphere 2,L.Exterior)) (b : H₂ (Sphere 2)),
      push 2 f b = z) : NilTest μ := by
  let _ := sphere
  apply test_of_homology basis
  obtain ⟨q,onto,zero⟩ := hopf _ x
  have e (y : groupHomology (Rep.trivial ℤ (L.GroupAt x) ℤ) 2) : y = 0 := by
    obtain ⟨z,rfl⟩ := onto y
    obtain ⟨f,b,rfl⟩ := h z
    exact zero _ f b
  exact ⟨fun y z => (e y).trans (e z).symm⟩

end TwoLink.Ambient
