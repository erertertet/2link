module

public import TwoLink.External.FibreSurgery
public import TwoLink.External.MorseRimHeight
public import TwoLink.External.NormalTransfer

/-!
# Gluing a height across a solid torus surgery

The exterior of the closed unit tube and the open inserted tube of
radius two cover the result. Matching values on the open annulus
therefore suffice for smooth gluing, including at both seams.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Site

open Set Function Filter Topology Manifold SurgerySpace Metric
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold

variable {B : FibreBody} (P : B.Site)

def far : Set B.X := (P.t.map '' (univ ×ˢ closedBall 0 1))ᶜ

lemma far_open : IsOpen P.far := (P.t.closed_cylinder 1).isOpen_compl

lemma far_map (z : Patch 1 1) : P.t.map z ∈ P.far ↔ 1 < ‖z.2‖ := by
  rw [far,mem_compl_iff,P.t.emb.injective.mem_set_image,mem_prod,mem_closedBall,dist_zero_right]
  simp

lemma far_old {x : B.X} (hx : x ∈ P.far) : x ∈ P.t.old := by
  apply P.t.outer_old
  rintro ⟨z,⟨-,hz⟩,rfl⟩
  exact hx ⟨z,⟨mem_univ _,ball_subset_closedBall hz⟩,rfl⟩

lemma far_rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, B.c (x,t) ∈ P.far := by
  have hu : univ ×ˢ ({0} : Set ℝ) ⊆ interior (B.c ⁻¹' P.far) := by
    rintro ⟨x,t⟩ ⟨_,h⟩
    obtain rfl : t = 0 := h
    have hm : B.c (x,0) ∈ P.far := by
      rintro ⟨z,_,hz⟩
      exact (B.rim_frontier x).2 (hz ▸ P.map_interior z)
    exact mem_interior_iff_mem_nhds.mpr ((B.smooth x).self_of_nhds.continuousAt
      (P.far_open.mem_nhds hm))
  obtain ⟨U,V,_,ho,hU,hV,h⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior hu
  filter_upwards [ho.mem_nhds (hV (mem_singleton 0))] with t hv x
  exact interior_subset (s := B.c ⁻¹' P.far) (h (show (x,t) ∈ U ×ˢ V from ⟨hU (mem_univ _),hv⟩))

lemma cases_result (y : P.result.X) :
    (∃ x ∈ P.far, P.t.transfer x = y) ∨ ∃ z : Patch 1 1, ‖z.2‖ < 2 ∧ P.t.insert z = y := by
  rcases P.t.cover y with ⟨x,rfl⟩ | ⟨z,rfl⟩
  · by_cases hx : x.val ∈ P.far
    · exact .inl ⟨x.val,hx,P.t.transfer_val _⟩
    obtain ⟨z,⟨-,hz⟩,he⟩ := not_not.mp hx
    have hv : z.2 ≠ 0 := P.t.map_mem_old.mp (he.symm ▸ x.property)
    refine .inr ⟨flip z,?_,?_⟩
    · rw [norm_flip,← dist_zero_right]
      exact lt_of_le_of_lt (mem_closedBall.mp hz) one_lt_two
    rw [← P.t.transfer_val,← he,P.t.transfer_map hv]
  · by_cases hz : ‖z.2‖ < 2
    · exact .inr ⟨z,hz,rfl⟩
    have ht := one_lt_two.trans_le (le_of_not_gt hz)
    have hv := norm_pos_iff.mp (one_pos.trans ht)
    refine .inl ⟨P.t.map (flip z),?_,?_⟩
    · rwa [P.far_map,norm_flip]
    rw [P.t.transfer_map (flip_nonzero hv),flip_flip hv]

structure Edit (H : B.Height) where
  g : Patch 1 1 → ℝ
  smooth : ∀ z, ‖z.2‖ < 2 → ContMDiffAt (Model 1 1) 𝓘(ℝ,ℝ) ∞ g z
  inside : ∀ z, ‖z.2‖ < 2 → g z ∈ Ioo 0 1
  agree : ∀ z, 1 < ‖z.2‖ → ‖z.2‖ < 2 → g z = H.f (P.t.map (flip z))
  clear : ∀ z, ‖z.2‖ ≤ 1 → ¬Morse.Critical 3 H.f (P.t.map z)

namespace Edit

variable {P} {H : B.Height} (A : P.Edit H)

lemma compatible {x : B.X} (hx : x ∈ P.far) {z : Patch 1 1} (hz : ‖z.2‖ < 2)
    (he : P.t.transfer x = P.t.insert z) : A.g z = H.f x := by
  rw [P.t.transfer_eq (P.far_old hx),P.t.keep_eq_insert] at he
  obtain rfl : x = P.t.map (flip z) := he.2
  exact A.agree z (by rwa [P.far_map,norm_flip] at hx) hz

lemma patch (y : P.result.X) : ∃ v : ℝ,
    (∀ x ∈ P.far, P.t.transfer x = y → v = H.f x) ∧
    ∀ z : Patch 1 1, ‖z.2‖ < 2 → P.t.insert z = y → v = A.g z := by
  rcases P.cases_result y with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
  · exact ⟨H.f x,fun a ha he => congrArg H.f
      (P.t.transfer_inj (P.far_old hx) (P.far_old ha) he.symm),
      fun z hz he => (A.compatible hx hz he.symm).symm⟩
  exact ⟨A.g z,fun x hx he => A.compatible hx hz he,
    fun w _ he => congrArg A.g (P.t.insert_open.injective he.symm)⟩

def f (y : P.result.X) : ℝ := (A.patch y).choose

lemma transfer {x : B.X} (hx : x ∈ P.far) : A.f (P.t.transfer x) = H.f x :=
  (A.patch _).choose_spec.1 _ hx rfl

lemma insert {z : Patch 1 1} (hz : ‖z.2‖ < 2) : A.f (P.t.insert z) = A.g z :=
  (A.patch _).choose_spec.2 _ hz rfl

lemma transfer_near {x : B.X} (hx : x ∈ P.far) : A.f ∘ P.t.transfer =ᶠ[𝓝 x] H.f :=
  (P.far_open.eventually_mem hx).mono fun _ hy => A.transfer hy

lemma insert_near {z : Patch 1 1} (hz : ‖z.2‖ < 2) : A.f ∘ P.t.insert =ᶠ[𝓝 z] A.g :=
  (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ hw => A.insert hw

lemma smooth_f : Morse.Smooth 3 A.f := by
  intro y
  rcases P.cases_result y with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
  · exact Morse.through_smooth (P.t.transfer_local P.smooth rfl (P.far_old hx))
      (A.transfer_near hx) (H.smooth x)
  exact Morse.through_smooth (P.t.insert_local P.smooth rfl z)
    (A.insert_near hz) (A.smooth z hz)

end Edit
end TwoLink.External.FibreBody.Site
