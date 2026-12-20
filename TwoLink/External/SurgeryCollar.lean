module

public import TwoLink.External.SurgeryShrink
public import TwoLink.External.SurgeryTransfer
public import TwoLink.External.NormalForm
public import TwoLink.External.Glue
public import TwoLink.Ambient.Cobordism

/-!
# Transporting the prescribed end collars

Restrict the old collar to a uniform open band disjoint from the core.
Reparametrize this band by a smooth embedding of the entire real line
that fixes zero and all sufficiently small inward parameters.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Topology Filter Manifold Ambient Function
open scoped ContDiff Manifold Topology

lemma Shrink.immersion {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (compress r) t := by
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv_eq_fderiv,((smooth r).differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv]
  change Injective (ContinuousLinearMap.toSpanSingleton ℝ (deriv (compress r) t))
  intro a b he
  exact mul_right_cancel₀ (pos hr t).ne' he

namespace Tube

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (E 5) Y]
    {p q : ℕ} (T : Tube Y p q) {S : Set Y}

theorem collar_radius [CompactSpace X] (c : EndCollar X S)
    (h : ∀ x, c.c (x,0) ∈ T.old) :
    ∃ r : ℝ, 0 < r ∧ ∀ x t, c.c (x,Shrink.compress r t) ∈ T.old := by
  obtain ⟨_,W,_,ho,hu,hv,hw⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (T.old.isOpen.preimage c.smooth.contMDiff.continuous)
    (by rintro ⟨x,t⟩ ⟨_,ht⟩; obtain rfl : t = 0 := ht; exact h x)
  obtain ⟨d,hd,hW⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hv (mem_singleton 0)))
  have hp : 0 < d/2 := by positivity
  refine ⟨d/2,hp,fun x t => hw (a := (x,Shrink.compress (d/2) t))
    ⟨hu (mem_univ _),hW (Metric.mem_ball.mpr ?_)⟩⟩
  rw [dist_zero_right,Real.norm_eq_abs]
  linarith [Shrink.bound hp t]

omit [ChartedSpace (E 5) Y] in
theorem transfer_embedding {Z : Type} [TopologicalSpace Z] {g : Z → Y}
    (hg : IsEmbedding g) (hm : ∀ z, g z ∈ T.old) : IsEmbedding (T.transfer ∘ g) := by
  have he : T.transfer ∘ g = T.keep ∘ codRestrict g T.old hm :=
    funext fun z => T.transfer_eq (hm z)
  rw [he]
  exact T.keep_open.isEmbedding.comp (hg.codRestrict T.old hm)

variable [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 5) ∞ Y]
    (hf : T.Smooth 5) (dim : p + q + 1 = 5)
    (c : EndCollar X S) {r : ℝ} (hr : 0 < r)
    (hm : ∀ x t, c.c (x,Shrink.compress r t) ∈ T.old)

def narrow (c : EndCollar X S) (r : ℝ) : X × ℝ → Y :=
  c.c ∘ Prod.map id (Shrink.compress r)

omit [T2Space Y] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 5) ∞ Y] in
theorem narrow_smooth {r : ℝ} :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ (narrow c r) :=
  c.smooth.contMDiff.comp (contMDiff_id.prodMap (Shrink.smooth r).contMDiff)

omit [T2Space Y] [IsManifold (𝓡 5) ∞ Y] in
include hr in
theorem narrow_immersion (z : X × ℝ) :
    IsDiffImmersionAt ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) (narrow c r) z := by
  have he : IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ (id : X → X) := IsSmoothEmbedding.id
  have hi : IsDiffImmersionAt (𝓡 4) (𝓡 4) id z.1 :=
    he.isImmersion.isDiffImmersionAt (by simp) _
  exact (c.smooth.isImmersion.isDiffImmersionAt (by simp) _).comp
    (hi.prodMap (Shrink.immersion hr z.2))

include hf hr hm in
theorem collar_smooth :
    letI := T.atlas dim
    IsSmoothEmbedding ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ (T.transfer ∘ narrow c r) := by
  let _ := T.atlas dim
  have := T.manifold hf dim
  have hd (z : X × ℝ) : IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ T.transfer (narrow c r z) :=
    T.transfer_local hf dim (hm _ _)
  have hg : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ (T.transfer ∘ narrow c r) :=
    fun z => (hd z).contMDiffAt.comp z (narrow_smooth c z)
  refine ⟨immersion_of_pointwise ?_,T.transfer_embedding
    (c.smooth.isEmbedding.comp (IsEmbedding.id.prodMap (Shrink.embedding hr))) (fun z => hm _ _)⟩
  intro z
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall hg)
    (((hd z).isDiffImmersionAt (by simp)).comp (narrow_immersion c hr z)) ?_
  · simp [ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D he
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,he]),by simp⟩

/-- The transported collar is contained in the image of the old one,
with its original parametrization on a full neighborhood of the end. -/
structure Collar (T : Tube Y p q) [ChartedSpace (E 5) T.Result] (c : EndCollar X S) where
  dst : EndCollar X (T.region S)
  carried : range dst.c ⊆ T.transfer '' (range c.c ∩ T.old)
  width : ℝ
  positive : 0 < width
  near : ∀ x t, |t| ≤ width → dst.c (x,t) = T.transfer (c.c (x,t))

include hf in
theorem collar [CompactSpace X] (hs : ∀ z, T.map z ∈ S) (h : ∀ x, c.c (x,0) ∈ frontier S) :
    letI := T.atlas dim
    Nonempty (T.Collar c) := by
  let _ := T.atlas dim
  obtain ⟨a,ha,hk⟩ := T.collar_radius c (fun x => T.frontier_old hs (h x))
  let d : EndCollar X (T.region S) := {
    c := T.transfer ∘ narrow c a
    smooth := T.collar_smooth hf dim c ha hk
    inside := by
      intro x t
      change T.transfer (c.c (x,Shrink.compress a t)) ∈ _ ↔ _
      rw [T.transfer_mem hs (hk x t),c.inside,Shrink.sign ha] }
  refine ⟨d,?_,a,ha,?_⟩
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    exact ⟨_,⟨⟨_,rfl⟩,hk x t⟩,rfl⟩
  intro x t ht
  change T.transfer (c.c (x,Shrink.compress a t)) = _
  rw [Shrink.near ha _ ht]

namespace Collar

variable [ChartedSpace (E 5) T.Result] {T} {c d : EndCollar X S}

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 5) ∞ Y] in
theorem zero (C : T.Collar c) (x : X) :
    C.dst.c (x,0) = T.transfer (c.c (x,0)) :=
  C.near x _ (by simpa using C.positive.le)

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 5) ∞ Y] in
theorem disjoint (C : T.Collar c) (D : T.Collar d) (h : Disjoint (range c.c) (range d.c)) :
    Disjoint (range C.dst.c) (range D.dst.c) := by
  apply Disjoint.mono C.carried D.carried
  apply disjoint_image_image
  rintro x ⟨hx,ho⟩ y ⟨hy,hp⟩ he
  exact disjoint_left.mp h hx ((T.transfer_inj ho hp he).symm ▸ hy)

end Collar
end Tube
end TwoLink.External.SurgerySpace
