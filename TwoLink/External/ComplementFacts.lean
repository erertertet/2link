module

public import TwoLink.ParafreeProof.FiniteNil
public import TwoLink.Ambient.Necessity
public import TwoLink.External.ComplementTube

/-!
# Complement groups and their marked abelianizations

The complement here is the open subset of the standard sphere used in
`TwoLink.Reduction`. Abstract homology calculations suffice. In particular,
the choice of a basis in Alexander duality need not agree with the chosen
normal generators of the group.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Algebra

variable {m : ℕ}

/-- One embedding of the disjoint union, with its component labels. -/
def linkMap (L : TwoLink m) (p : Fin m × Sphere 2) : Sphere 4 := L.component p.1 p.2

theorem range_linkMap (L : TwoLink m) : Set.range (linkMap L) = L.carrier := by
  ext y
  simp only [linkMap, Set.mem_range, Prod.exists, carrier, Set.mem_iUnion]

theorem linkMap_closedEmbedding (L : TwoLink m) :
    Topology.IsClosedEmbedding (linkMap L) := by
  refine Continuous.isClosedEmbedding (continuous_prod_of_discrete_left.mpr
    fun i => (L.smoothEmbedding i).isEmbedding.continuous) ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change L.component i x = L.component j y at h
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (L.disjoint hne) ⟨x,h⟩ ⟨y,rfl⟩
  subst j
  exact congrArg (Prod.mk i) ((L.smoothEmbedding i).isEmbedding.injective h)

theorem isOpen_complement (L : TwoLink m) : IsOpen (L.carrierᶜ) := by
  rw [← range_linkMap]
  exact (linkMap_closedEmbedding L).isClosed_range.isOpen_compl

private theorem sphere_connected (n : ℕ) (hn : 0 < n) : PathConnectedSpace (Sphere n) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine isPathConnected_sphere ?_ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  norm_cast
  omega

/-- If the components covered the whole sphere, their labels would give a
nonconstant continuous function from a connected space into a discrete one. -/
theorem complement_nonempty (hm : 2 ≤ m) (L : TwoLink m) : Nonempty L.Complement := by
  let := sphere_connected 4 (by decide)
  let := sphere_connected 2 (by decide)
  by_contra h
  have hs : Function.Surjective (linkMap L) := by
    intro y
    change y ∈ Set.range (linkMap L)
    rw [range_linkMap]
    exact Classical.byContradiction fun hy => h ⟨⟨y,hy⟩⟩
  let e := (linkMap_closedEmbedding L).isEmbedding.toHomeomorphOfSurjective hs
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sphere 2))
  have heq := isPreconnected_univ.constant e.symm.continuous.fst.continuousOn
    (Set.mem_univ (e (i,p))) (Set.mem_univ (e (j,p)))
  simp only [Homeomorph.symm_apply_apply] at heq
  exact Nat.zero_ne_one (congrArg Fin.val heq)

/-- The free abelian group on the components in integral coordinates. -/
def abelianCoordinates (m : ℕ) :
    Group.Abelianization (FreeGroup (Fin m)) ≃* Multiplicative (Fin m → ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative ((FreeAddCommGroup.equivFinsupp _).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ _).toAddEquiv))

/-- Normal generation gives a surjection on abelianizations. A second
surjection to the free abelian group of the same rank then gives a
surjective endomorphism of a Hopfian group. -/
theorem basis_of_abelian_surjection {G : Type} [Group G] {μ : Fin m → G}
    (hn : Subgroup.normalClosure (Set.range μ) = ⊤)
    (e : Group.Abelianization G →* Multiplicative (Fin m → ℤ))
    (he : Function.Surjective e) : AbelianBasis μ := by
  let f := Group.Abelianization.map (FreeGroup.lift μ)
  have hs : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← normal_generators_map hn (Group.Abelianization.surjective_of G)]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact ⟨Group.Abelianization.of (FreeGroup.of i), by
      simp [f, Group.Abelianization.map_of]⟩
  let : Group.FG (Group.Abelianization (FreeGroup (Fin m))) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of _)
  let b := (abelianCoordinates m).symm.toMonoidHom.comp e
  have hb : Function.Surjective b := (abelianCoordinates m).symm.surjective.comp he
  have hi := NilFinite.hopfian (f := b.comp f) (hb.comp hs)
  exact ⟨fun _ _ hx => hi (congrArg b hx), hs⟩

theorem basis_of_normal {G : Type} [Group G] {μ : Fin m → G}
    (hn : Subgroup.normalClosure (Set.range μ) = ⊤)
    (e : Group.Abelianization G ≃* Multiplicative (Fin m → ℤ)) : AbelianBasis μ :=
  basis_of_abelian_surjection hn e.toMonoidHom e.surjective

/-- The part of Alexander duality for a disjoint union of spheres, without
smoothness assumptions, meridian coordinates, or group-homology data. -/
def AlexanderSpheres : Prop :=
  ∀ (n : ℕ) (f : Fin n × Sphere 2 → Sphere 4), Topology.IsEmbedding f →
    let X := ↥((Set.range f)ᶜ)
    Nonempty (Ambient.H 1 X ≃+ (Fin n → ℤ)) ∧ Subsingleton (Ambient.H₂ X)

/-- Only the abstract degree-one Hurewicz isomorphism is used. -/
def DegreeOne : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
    Nonempty (Group.Abelianization (FundamentalGroup X x) ≃* Multiplicative (Ambient.H 1 X))

/-- Only surjectivity of the last nonzero arrow in the Hopf sequence. -/
def HopfSurjection : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
    ∃ h : Ambient.H₂ X →+ groupHomology (Rep.trivial ℤ (FundamentalGroup X x) ℤ) 2,
      Function.Surjective h

theorem hopfSurjection_of_Hopf (hopf : Ambient.Hopf) : HopfSurjection := by
  intro X _ _ x
  obtain ⟨h,hs,_⟩ := hopf X x
  exact ⟨h,hs⟩

theorem h₂_zero_of_hopf (hopf : HopfSurjection) {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [Subsingleton (Ambient.H₂ X)] (x : X) :
    H2Zero (FundamentalGroup X x) := by
  obtain ⟨_, hs⟩ := hopf X x
  exact hs.subsingleton

/-- No identification of the actual meridians with a basis under either
homological isomorphism is an input to this implication. -/
theorem meridional_of_homology (hur : DegreeOne) (hopf : HopfSurjection)
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (fg : Group.FG (FundamentalGroup X x)) (μ : Fin m → FundamentalGroup X x)
    (hn : Subgroup.normalClosure (Set.range μ) = ⊤)
    (h₁ : Ambient.H 1 X ≃+ (Fin m → ℤ)) (h₂ : Subsingleton (Ambient.H₂ X)) :
    Meridional m (FundamentalGroup X x) := by
  obtain ⟨e⟩ := hur X x
  exact ⟨fg, ⟨μ, hn, basis_of_normal hn (e.trans (AddEquiv.toMultiplicative h₁))⟩,
    h₂_zero_of_hopf hopf x⟩

theorem fg_of_exterior (L : TwoLink m) [PathConnectedSpace L.Complement]
    (core : HasCompactCore L.Complement) (x : L.Complement) : Group.FG (L.LinkGroup x) := by
  let V : TopologicalSpace.Opens (Sphere 4) := ⟨L.carrierᶜ, isOpen_complement L⟩
  let : ChartedSpace (E 4) L.Complement := inferInstanceAs (ChartedSpace (E 4) V)
  exact fg_of_compact_core 4 core x

end TwoLink.External
