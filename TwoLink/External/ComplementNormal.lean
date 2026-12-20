module

public import TwoLink.External.ComplementConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Normal generators from the intersections with the tubes

For a family of disjoint simply connected open sets attached to a
path connected open set, van Kampen extends homomorphisms trivial on the
intersection groups. This is the only van Kampen input used here. The
intersection groups in the link application are cyclic by polar coordinates
and the winding number isomorphism.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open FundamentalGroup

/-- Extension part of van Kampen for an open cover by a central set A
and disjoint copies of B, where each intersection is parametrized by D.
The paths from the intersections to the basepoint implement change of
basepoint in A. -/
def VanKampenExtension : Prop :=
  ∀ (X A B D ι : Type) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace D] [PathConnectedSpace A]
    [SimplyConnectedSpace B] [PathConnectedSpace D] [Finite ι]
    (u : C(A,X)) (v : ι → C(B,X)) (e : C(D,B)) (w : ι → C(D,A)),
    Topology.IsOpenEmbedding u → (∀ i, Topology.IsOpenEmbedding (v i)) →
    Topology.IsOpenEmbedding e → (∀ i d, u (w i d) = v i (e d)) →
    (∀ i b, v i b ∈ Set.range u ↔ b ∈ Set.range e) →
    Pairwise (fun i j => Disjoint (Set.range (v i)) (Set.range (v j))) →
    (∀ x, x ∈ Set.range u ∨ ∃ i, x ∈ Set.range (v i)) →
    ∀ (a : A) (d : D) (p : ∀ i, Path (w i d) a) (G : Type) [Group G]
      (φ : FundamentalGroup A a →* G),
      (∀ i g, φ (fundamentalGroupMulEquivOfPath (p i) (FundamentalGroup.map (w i) d g)) = 1) →
        ∃ ψ : FundamentalGroup X (u a) →* G, φ = ψ.comp (FundamentalGroup.map u a)

namespace ProductTube

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

private theorem prod_paths {x y : A × B} (p q : Path x y)
    (h₁ : (p.map continuous_fst).Homotopic (q.map continuous_fst))
    (h₂ : (p.map continuous_snd).Homotopic (q.map continuous_snd)) : p.Homotopic q := by
  obtain ⟨F⟩ := h₁
  obtain ⟨G⟩ := h₂
  refine ⟨{
    toFun := fun t => (F t, G t)
    continuous_toFun := F.continuous.prodMk G.continuous
    map_zero_left := fun t => Prod.ext (F.toHomotopy.apply_zero t) (G.toHomotopy.apply_zero t)
    map_one_left := fun t => Prod.ext (F.toHomotopy.apply_one t) (G.toHomotopy.apply_one t)
    prop' := fun t s h => Prod.ext (F.eq_fst t h) (G.eq_fst t h) }⟩

theorem simplyConnected_prod [SimplyConnectedSpace A] [SimplyConnectedSpace B] :
    SimplyConnectedSpace (A × B) :=
  simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, fun p q =>
    prod_paths p q (SimplyConnectedSpace.paths_homotopic _ _)
      (SimplyConnectedSpace.paths_homotopic _ _)⟩

theorem cyclic_prod [SimplyConnectedSpace A] (x : A × B)
    [IsCyclic (FundamentalGroup B x.2)] : IsCyclic (FundamentalGroup (A × B) x) := by
  apply isCyclic_of_injective (G' := FundamentalGroup B x.2) (FundamentalGroup.map ContinuousMap.snd x)
  intro p q h
  obtain ⟨u,hu⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  obtain ⟨v,hv⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
  replace h := congrArg FundamentalGroup.toPath h
  change p.toPath.map ContinuousMap.snd = q.toPath.map ContinuousMap.snd at h
  rw [← hu, ← hv, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at h
  suffices h' : p.toPath = q.toPath from congrArg FundamentalGroup.fromPath h'
  rw [← hu, ← hv]
  exact Path.Homotopic.Quotient.eq.mpr (prod_paths u v
    (SimplyConnectedSpace.paths_homotopic _ _) (Path.Homotopic.Quotient.eq.mp h))

abbrev NormalCoords := ↥(Set.Ioi (0:ℝ)) × AddCircle (1:ℝ)
abbrev Overlap := Sphere 2 × NormalCoords
abbrev Tube := Sphere 2 × E 2

def polar : NormalCoords ≃ₜ ↥(({0} : Set (E 2))ᶜ) := by
  let e : ℂ ≃L[ℝ] E 2 := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Complex.finrank_real_complex,finrank_euclideanSpace_fin])
  let h : ↥(({0} : Set ℂ)ᶜ) ≃ₜ ↥(({0} : Set (E 2))ᶜ) :=
    e.toHomeomorph.subtype fun z => show z ≠ 0 ↔ e z ≠ 0 by simp
  exact (Homeomorph.prodComm _ _).trans
    (((AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl _)).trans
      ((homeomorphUnitSphereProd ℂ).symm.trans h))

def punctured : C(Overlap, Tube) :=
  ⟨fun u => (u.1, (polar u.2).val),
    continuous_fst.prodMk (polar.continuous.comp continuous_snd).subtypeVal⟩

theorem open_punctured : Topology.IsOpenEmbedding punctured :=
  Topology.IsOpenEmbedding.id.prodMap
    ((isOpen_compl_singleton (x := (0 : E 2))).isOpenEmbedding_subtypeVal.comp
      polar.isOpenEmbedding)

theorem punctured_range (p : Tube) : p ∈ Set.range punctured ↔ p.2 ≠ 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact (polar q.2).property
  · intro h
    exact ⟨(p.1,polar.symm ⟨p.2,h⟩), Prod.ext rfl (congrArg Subtype.val
      (polar.apply_symm_apply ⟨p.2,h⟩))⟩

theorem cyclic_overlap (x : Overlap) : IsCyclic (FundamentalGroup Overlap x) := by
  have := simplyConnected_sphere (n := 2) le_rfl
  have : ContractibleSpace ↥(Set.Ioi (0:ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  have : IsCyclic (FundamentalGroup (AddCircle (1:ℝ)) x.2.2) :=
    isCyclic_of_injective (AddCircle.windingNumberIso x.2.2).toMonoidHom
      (AddCircle.windingNumberIso x.2.2).injective
  have : IsCyclic (FundamentalGroup NormalCoords x.2) := cyclic_prod x.2
  exact cyclic_prod x

theorem pathConnected_overlap : PathConnectedSpace Overlap := by
  have := simplyConnected_sphere (n := 2) le_rfl
  have : ContractibleSpace ↥(Set.Ioi (0:ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  infer_instance

theorem simplyConnected_tube : SimplyConnectedSpace Tube := by
  have := simplyConnected_sphere (n := 2) le_rfl
  exact simplyConnected_prod

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L)

def tubeMap (i : Fin m) : C(Tube, Sphere 4) :=
  ⟨fun p => T.chart ((i,p.1),p.2),
    T.cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩

theorem tubeOpen (i : Fin m) : Topology.IsOpenEmbedding (T.tubeMap i) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (T.tubeMap i).continuous
  · intro p q h
    exact congrArg (fun b => (b.1.2,b.2)) (T.inj h)
  intro s hs
  let V := {p : (Fin m × Sphere 2) × E 2 | p.1.1 = i ∧ (p.1.2,p.2) ∈ s}
  have hv : IsOpen V :=
    ((isOpen_discrete ({i} : Set (Fin m))).preimage continuous_fst.fst).inter
      (hs.preimage (continuous_fst.snd.prodMk continuous_snd))
  have he : T.tubeMap i '' s = T.chart '' V := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨((i,p.1),p.2), ⟨rfl,hp⟩, rfl⟩
    · rintro ⟨⟨⟨j,x⟩,z⟩,⟨hj,hp⟩,rfl⟩
      change j = i at hj
      subst j
      exact ⟨(x,z),hp,rfl⟩
  rw [he]
  exact T.chart.isOpen_image_of_subset_source hv (by rw [T.source];exact Set.subset_univ _)

theorem tubeDisjoint :
    Pairwise (fun i j => Disjoint (Set.range (T.tubeMap i)) (Set.range (T.tubeMap j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  exact hij (congrArg (fun b => b.1.1) (T.inj hq.symm))

theorem tubeCover (x : Sphere 4) : x ∈ L.carrierᶜ ∨ ∃ i, x ∈ Set.range (T.tubeMap i) := by
  by_cases h : x ∈ L.carrier
  · obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp h
    exact Or.inr ⟨i,(y,0),T.zero i y⟩
  exact Or.inl h

def overlapMap (i : Fin m) : C(Overlap,L.Complement) :=
  ⟨fun p => ⟨T.tubeMap i (punctured p),
    (T.off_link _ _).mpr ((punctured_range _).mp ⟨p,rfl⟩)⟩,
    ((T.tubeMap i).continuous.comp punctured.continuous).subtype_mk _⟩

theorem tubeRange (i : Fin m) (b : Tube) :
    T.tubeMap i b ∈ Set.range (Subtype.val : L.Complement → Sphere 4) ↔
      b ∈ Set.range punctured := by
  rw [punctured_range, ← T.off_link (i,b.1) b.2]
  change _ ↔ T.tubeMap i b ∈ L.carrierᶜ
  exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

include T in
/-- Van Kampen applied to the quotient by the normal closure of one
winding generator from each punctured tube. The quotient map factors
through the fundamental group of the ambient sphere and is trivial. -/
theorem normalGenerators (vk : VanKampenExtension) (ho : IsOpen (L.carrierᶜ))
    [PathConnectedSpace L.Complement] (x : L.Complement) :
    ∃ μ : Fin m → L.LinkGroup x, Subgroup.normalClosure (Set.range μ) = ⊤ := by
  have := simplyConnected_sphere (n := 4) (by decide)
  have := simplyConnected_tube
  have := pathConnected_overlap
  obtain ⟨d⟩ := (inferInstance : Nonempty Overlap)
  have := cyclic_overlap d
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := FundamentalGroup Overlap d)
  let p (i : Fin m) := PathConnectedSpace.somePath (T.overlapMap i d) x
  let f (i : Fin m) : FundamentalGroup Overlap d →* L.LinkGroup x :=
    (fundamentalGroupMulEquivOfPath (p i)).toMonoidHom.comp
      (FundamentalGroup.map (T.overlapMap i) d)
  let μ := fun i => f i g
  let N := Subgroup.normalClosure (Set.range μ)
  let φ := QuotientGroup.mk' N
  let u : C(L.Complement,Sphere 4) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hcover (y : Sphere 4) : y ∈ Set.range u ∨ ∃ i, y ∈ Set.range (T.tubeMap i) := by
    exact (T.tubeCover y).imp_left fun h => ⟨⟨y,h⟩,rfl⟩
  have hφ (i : Fin m) (z : FundamentalGroup Overlap d) : φ (f i z) = 1 := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
    have h : φ (f i g) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (show f i g ∈ Set.range μ from ⟨i,rfl⟩))
    rw [map_zpow, map_zpow, h, one_zpow]
  obtain ⟨ψ,hψ⟩ := vk _ _ _ _ _ u T.tubeMap punctured T.overlapMap
    ho.isOpenEmbedding_subtypeVal T.tubeOpen open_punctured (fun _ _ => rfl)
    T.tubeRange T.tubeDisjoint hcover x d p _ φ hφ
  refine ⟨μ, Subgroup.eq_top_iff' N |>.mpr ?_⟩
  intro z
  apply (QuotientGroup.eq_one_iff _).mp
  change φ z = 1
  rw [hψ,MonoidHom.comp_apply,Subsingleton.elim (FundamentalGroup.map u x z) 1,map_one]

end ProductTube

theorem complementFacts_of_homology (alex : AlexanderSpheres) (hur : DegreeOne)
    (hopf : HopfSurjection)
    (tubes : ∀ (n : ℕ), 2 ≤ n → ∀ L : TwoLink n, Nonempty (ProductTube L))
    (vk : VanKampenExtension) :
    ComplementFacts := by
  intro n hn L
  obtain ⟨x⟩ := complement_nonempty hn L
  obtain ⟨T⟩ := tubes n hn L
  have := T.connected hn
  obtain ⟨μ, hμ⟩ := T.normalGenerators vk (isOpen_complement L) x
  have duality := alex n (linkMap L) (linkMap_closedEmbedding L).isEmbedding
  rw [range_linkMap] at duality
  obtain ⟨⟨h₁⟩, h₂⟩ := duality
  exact ⟨x, meridional_of_homology hur hopf x (fg_of_exterior L (T.compactCore x) x) μ hμ h₁ h₂⟩

end TwoLink.External
