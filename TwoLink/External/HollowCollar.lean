module

import Mathlib.Analysis.InnerProductSpace.Calculus
public import TwoLink.External.Hollow
public import TwoLink.External.SurgeryCollar

/-!
# Smooth radial collars of the two round ends

The radial parameter agrees with affine distance near each end.
Farther away its speed decreases to keep the collars disjoint.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hollow

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Topology SurgerySpace Ambient

namespace Band

variable (p : E 5) (d c r : ℝ)

def radius (t : ℝ) : ℝ := d + c * Shrink.compress r t

def map (z : Sphere 4 × ℝ) : E 5 :=
  p + radius d c r z.2 • z.1.val

def recover (z : E 5) : Sphere 4 × ℝ := (unit (z-p),(‖z-p‖-d)/c)

lemma smooth : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ (map p d c r) := by
  have : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContDiff ℝ ∞ (radius d c r) :=
    contDiff_const.add (contDiff_const.mul (Shrink.smooth r))
  exact contMDiff_const.add ((hs.contMDiff.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst))

variable {d c r} (hr : 0 < r) (hc : c ≠ 0) (h : ∀ t, 0 < radius d c r t)

include h in
lemma norm (z : Sphere 4 × ℝ) : ‖map p d c r z - p‖ = radius d c r z.2 := by
  rw [map,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (h z.2).le,
    norm_eq_of_mem_sphere,mul_one]

include h hc in
lemma comp : recover p d c ∘ map p d c r = Prod.map id (Shrink.compress r) := by
  ext z : 1
  apply Prod.ext
  · change unit (map p d c r z - p) = z.1
    rw [map,add_sub_cancel_left,unit_smul _ (h _)]
  change (‖map p d c r z - p‖ - d)/c = Shrink.compress r z.2
  rw [norm p h,radius,add_sub_cancel_left,mul_div_cancel_left₀ _ hc]

include h in
lemma recover_smooth (z : Sphere 4 × ℝ) :
    ContMDiffAt (𝓡 5) ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞ (recover p d c) (map p d c r z) := by
  have hn : map p d c r z - p ≠ 0 := norm_pos_iff.mp (by rw [norm p h]; exact h _)
  have hs : ContDiffAt ℝ ∞ (fun y : E 5 => y - p) (map p d c r z) :=
    contDiffAt_id.sub contDiffAt_const
  exact ((unit_smooth hn).comp (map p d c r z) hs.contMDiffAt).prodMk
    ((((contDiffAt_norm ℝ hn).comp (map p d c r z) hs).sub contDiffAt_const).div_const c).contMDiffAt

include hr h hc in
lemma embedding : IsEmbedding (map p d c r) := by
  let S := range (map p d c r)
  have ht : Continuous (recover p d c ∘ (Subtype.val : S → E 5)) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨_,z,rfl⟩
    exact (recover_smooth p h z).continuousAt.comp (f := (Subtype.val : S → E 5))
      (x := ⟨map p d c r z,mem_range_self _⟩) continuous_subtypeVal.continuousAt
  refine IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp
    ((smooth p d c r).continuous.subtype_mk (fun x => mem_range_self x)) ht ?_)
  change IsEmbedding (recover p d c ∘ map p d c r)
  rw [comp p hc h]
  exact IsEmbedding.id.prodMap (Shrink.embedding hr)

include hr h hc in
lemma smooth_embedding :
    IsSmoothEmbedding ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ (map p d c r) := by
  refine ⟨immersion_of_pointwise ?_,embedding p hr hc h⟩
  intro z
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall (smooth p d c r)) ?_ ?_
  · simp [ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · apply IsDiffImmersionAt.of_comp (((smooth p d c r) z).mdifferentiableAt (by simp))
      ((recover_smooth p h z).mdifferentiableAt (by simp))
    rw [comp p hc h]
    have hi : IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ (id : Sphere 4 → Sphere 4) :=
      IsSmoothEmbedding.id
    exact (hi.isImmersion.isDiffImmersionAt (by simp) z.1).prodMap (Shrink.immersion hr z.2)
  · intro D he
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,he]),by simp⟩

end Band

variable (H : Hollow)

lemma outer_radius (t : ℝ) : 4/5 < Band.radius 1 (-1) (1/10) t := by
  unfold Band.radius
  linarith [(abs_lt.mp (Shrink.bound (by norm_num : (0:ℝ) < 1/10) t)).2]

lemma outer_pos (t : ℝ) : 0 < Band.radius 1 (-1) (1/10) t :=
  (by norm_num : (0:ℝ) < 4/5).trans (outer_radius t)

lemma inner_pos (t : ℝ) : 0 < Band.radius H.r 1 (H.r/4) t := by
  unfold Band.radius
  linarith [(abs_lt.mp (Shrink.bound (show 0 < H.r/4 by linarith [H.pos]) t)).1,H.pos]

lemma outer_norm (z : Sphere 4 × ℝ) :
    ‖Band.map 0 1 (-1) (1/10) z‖ = Band.radius 1 (-1) (1/10) z.2 := by
  simpa only [sub_zero] using Band.norm 0 outer_pos z

lemma inner_norm (z : Sphere 4 × ℝ) : ‖Band.map H.p H.r 1 (H.r/4) z‖ < 4/5 := by
  have h := norm_le_norm_sub_add (Band.map H.p H.r 1 (H.r/4) z) H.p
  rw [Band.norm _ H.inner_pos,Band.radius] at h
  linarith [(abs_lt.mp (Shrink.bound (show 0 < H.r/4 by linarith [H.pos]) z.2)).2,
    H.bound,H.small]

def incoming : EndCollar (Sphere 4) H.region where
  c := Band.map 0 1 (-1) (1/10)
  smooth := Band.smooth_embedding 0 (by norm_num) (by norm_num) outer_pos
  inside x t := by
    have h := norm_le_norm_sub_add (Band.map 0 1 (-1) (1/10) (x,t)) H.p
    rw [outer_norm] at h
    have hl : H.r ≤ ‖Band.map 0 1 (-1) (1/10) (x,t) - H.p‖ := by
      linarith [H.bound,H.small,outer_radius t]
    rw [H.mem_region,and_iff_left hl,outer_norm,Band.radius,
      ← Shrink.sign (by norm_num : (0:ℝ) < 1/10) t]
    change 1 + (-1) * Shrink.compress (1/10) t ≤ 1 ↔ 0 ≤ Shrink.compress (1/10) t
    constructor <;> intro <;> linarith

def outgoing : EndCollar (Sphere 4) H.region where
  c := Band.map H.p H.r 1 (H.r/4)
  smooth := Band.smooth_embedding H.p (by linarith [H.pos]) one_ne_zero H.inner_pos
  inside x t := by
    have hl := (H.inner_norm (x,t)).le.trans (by norm_num : (4:ℝ)/5 ≤ 1)
    rw [H.mem_region,and_iff_right hl,Band.norm _ H.inner_pos,Band.radius,
      ← Shrink.sign (show 0 < H.r/4 by linarith [H.pos]) t,one_mul]
    change H.r ≤ H.r + Shrink.compress (H.r/4) t ↔ 0 ≤ Shrink.compress (H.r/4) t
    constructor <;> intro <;> linarith

lemma separate : Disjoint (range H.incoming.c) (range H.outgoing.c) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨y,h⟩
  have hs : ‖H.outgoing.c y‖ < 4/5 := H.inner_norm y
  have ht : 4/5 < ‖H.incoming.c z‖ := (outer_radius z.2).trans_eq (outer_norm z).symm
  exact (ht.trans (h ▸ hs)).false

lemma incoming_eq (x : Sphere 4) {t : ℝ} (ht : |t| ≤ 1/10) :
    H.incoming.c (x,t) = (1-t) • x.val := by
  change Band.map 0 1 (-1) (1/10) (x,t) = _
  simp only [Band.map,Band.radius,zero_add,neg_mul,one_mul,Shrink.near (by norm_num : (0:ℝ) < 1/10) t ht,sub_eq_add_neg]

lemma incoming_zero (x : Sphere 4) : H.incoming.c (x,0) = x.val := by
  rw [H.incoming_eq x (by norm_num),sub_zero,one_smul]

lemma outgoing_zero (x : Sphere 4) : H.outgoing.c (x,0) = H.p + H.r • x.val := by
  change Band.map H.p H.r 1 (H.r/4) (x,0) = _
  simp [Band.map,Band.radius,Shrink.zero (show 0 < H.r/4 by linarith [H.pos])]

lemma mem_interior {z : E 5} :
    z ∈ interior H.region ↔ ‖z‖ < 1 ∧ H.r < ‖z - H.p‖ := by
  rw [region,interior_inter,interior_closedBall _ one_ne_zero,interior_compl,
    closure_ball _ H.pos.ne']
  simp [mem_closedBall,mem_ball,dist_eq_norm]

lemma outer_mem (x : Sphere 4) : x.val ∈ H.region :=
  H.incoming_zero x ▸ (H.incoming.inside x 0).mpr le_rfl

lemma inner_mem (x : Sphere 4) : H.p + H.r • x.val ∈ H.region :=
  H.outgoing_zero x ▸ (H.outgoing.inside x 0).mpr le_rfl

lemma inner_dist (x : Sphere 4) : ‖H.p + H.r • x.val - H.p‖ = H.r := by
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg H.pos.le,norm_eq_of_mem_sphere,mul_one]

lemma inner_point {z : E 5} (hz : ‖z - H.p‖ = H.r) :
    H.p + H.r • (unit (z - H.p)).val = z := by
  have hn : z - H.p ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact H.pos)
  rw [unit_val hn,hz,smul_inv_smul₀ H.pos.ne',add_sub_cancel]

lemma boundary : frontier H.region = range (fun x => H.incoming.c (x,0)) ∪
    range (fun x => H.outgoing.c (x,0)) := by
  rw [H.compact.isClosed.frontier_eq]
  simp only [H.incoming_zero,H.outgoing_zero]
  ext z
  rw [Set.mem_sdiff,H.mem_interior]
  constructor
  · rintro ⟨hz,hn⟩
    obtain ⟨hz₁,hz₂⟩ := H.mem_region.mp hz
    rcases hz₁.eq_or_lt with he | hl
    · exact Or.inl ⟨⟨z,mem_sphere_zero_iff_norm.mpr he⟩,rfl⟩
    exact Or.inr ⟨_,H.inner_point (hz₂.eq_of_not_lt (fun h => hn ⟨hl,h⟩)).symm⟩
  rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact ⟨H.outer_mem x,fun h => (norm_eq_of_mem_sphere x).not_lt h.1⟩
  exact ⟨H.inner_mem x,fun h => (H.inner_dist x).symm.not_lt h.2⟩

end TwoLink.External.Hollow
