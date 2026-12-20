module

public import TwoLink.External.UncapSheet

/-!
# Recovering standard slice disks from a capped cobordism

In the straightened chart, truncate the extended disks at a small
cap radius, invert, and rescale. On the outer half of the unit ball
the two inversions cancel, giving precisely the required radial collar.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Uncap

open Set Topology Metric Function Filter Manifold Ambient CapEnds
open scoped ContDiff Manifold

variable {V : Cobordism (Sphere 4)} {C : Capped V} {p : Sphere 4}
  {m : ℕ} {L : TwoLink m}

lemma scale_regular {n : ℕ} {r : ℝ} (hr : 0 < r) (x : E n) :
    IsDiffImmersionAt (𝓡 n) (𝓡 n) (fun y => r • y) x := by
  apply immersion_of_injective
  change Injective (fderiv ℝ (r • (id : E n → E n)) x)
  rw [((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).fderiv]
  exact smul_right_injective _ hr.ne'

namespace Straight

variable (P : Straight C (pole C p)) (F : V.Filling (fromSphere L))

def coord (i : Fin m) (x : E 3) := P.chart (sheet C F i x)

lemma regular (i : Fin m) (x : E 3) :
    ContDiffAt ℝ ∞ (P.coord F i) x ∧ IsDiffImmersionAt (𝓡 3) (𝓡 5) (P.coord F i) x := by
  have h := sheet_avoid C F p i x
  obtain ⟨hs,hi⟩ := sheet_regular C F i x
  exact ⟨contMDiffAt_iff_contDiffAt.mp ((P.smooth _ h).comp x hs),
    (P.immersion _ h).comp hi⟩

lemma coord_small {i : Fin m} {x : E 3} (h : ‖P.coord F i x‖ ≤ P.radius) :
    1 ≤ ‖x‖ ∧ ‖P.coord F i x‖ = ‖x‖⁻¹ := by
  have hl := h.trans P.bound.le
  apply sheet_cap C F i hl
  exact P.inj (sheet_avoid C F p i x) (pole_off_cap C p hl) (P.agree _ h).symm

lemma nonzero (i : Fin m) (x : E 3) : P.coord F i x ≠ 0 := by
  intro e
  have h := P.coord_small F (i := i) (x := x) (by rw [e,norm_zero]; exact P.positive.le)
  have hn := inv_pos.mpr (zero_lt_one.trans_le h.1)
  rw [← h.2,e,norm_zero] at hn
  exact lt_irrefl _ hn

def scale := P.radius / 2

lemma scale_pos : 0 < P.scale := half_pos P.positive

lemma scale_lt : P.scale < P.radius := half_lt_self P.positive

def disk (i : Fin m) (x : E 3) := P.scale • invert (P.coord F i (P.scale⁻¹ • x))

lemma disk_smooth (i : Fin m) (x : E 3) : ContDiffAt ℝ ∞ (P.disk F i) x := by
  let g (z : E 3) := P.scale⁻¹ • z
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_id.const_smul _
  have hc := ((P.regular F i (g x)).1).comp x hg
  exact ((invert_smooth (P.nonzero F i (g x))).comp x hc).const_smul P.scale

lemma disk_regular (i : Fin m) (x : E 3) : Injective (fderiv ℝ (P.disk F i) x) := by
  let g (z : E 3) := P.scale⁻¹ • z
  have hg := scale_regular (inv_pos.mpr P.scale_pos) x
  have hc := ((P.regular F i (g x)).2).comp (f := g) hg
  have hi := (invert_regular (P.nonzero F i (g x))).comp (f := P.coord F i ∘ g) hc
  exact injective_of_immersion ((scale_regular P.scale_pos _).comp
    (f := invert ∘ P.coord F i ∘ g) hi)

lemma disk_inj {i j : Fin m} {x y : E 3} (he : P.disk F i x = P.disk F j y) :
    i = j ∧ x = y := by
  have h := congrArg invert (smul_right_injective _ P.scale_pos.ne' he)
  rw [invert_invert (P.nonzero F _ _),invert_invert (P.nonzero F _ _)] at h
  obtain ⟨hij,hxy⟩ := sheet_injective C F
    (P.inj (sheet_avoid C F p _ _) (sheet_avoid C F p _ _) h)
  exact ⟨hij,smul_right_injective _ (inv_ne_zero P.scale_pos.ne') hxy⟩

lemma disk_inside (i : Fin m) {x : E 3} (hx : x ∈ ball (0:E 3) 1) :
    P.disk F i x ∈ ball (0:E 5) 1 := by
  rw [disk,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos P.scale_pos,
    invert_norm (P.nonzero F _ _),mul_inv_lt_iff₀ (norm_pos_iff.mpr (P.nonzero F _ _)),one_mul]
  by_contra! h
  obtain ⟨hl,hr⟩ := P.coord_small F (h.trans P.scale_lt.le)
  rw [hr,inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hl),norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos P.scale_pos,mul_inv_cancel_left₀ P.scale_pos.ne'] at h
  exact h.not_gt (by simpa [mem_ball] using hx)

lemma disk_collar (i : Fin m) (x : Sphere 2) {r : ℝ} (hr : 1/2 ≤ r) :
    P.disk F i (r • x.val) = r • (L.component i x).val := by
  let t := P.scale⁻¹ * r
  have ht : 1 ≤ t := (one_le_inv_mul₀ P.scale_pos).mpr
    (le_trans (by unfold scale; linarith [P.bound]) hr)
  have hp := zero_lt_one.trans_le ht
  have hs : P.scale * t = r := mul_inv_cancel_left₀ P.scale_pos.ne' _
  have hq : t⁻¹ ≤ P.radius := by
    rw [inv_le_iff_one_le_mul₀ hp,show P.radius = 2 * P.scale by unfold scale; ring,
      mul_assoc,hs]
    linarith
  have hn : ‖t • x.val‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mem_sphere_zero_iff_norm.mp x.property,mul_one]
  have he : P.coord F i (t • x.val) = t⁻¹ • (L.component i x).val := by
    rw [coord,sheet_large C F i (hn.symm ▸ ht),ray_eq,hn,angle_smul _ hp,P.agree]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,
      mem_sphere_zero_iff_norm.mp (L.component i x).property,mul_one]
    exact hq
  have hv := invert_out (L.component i x,t⁻¹) (inv_pos.mpr hp)
  change invert (t⁻¹ • (L.component i x).val) = (t⁻¹)⁻¹ • (L.component i x).val at hv
  rw [disk,smul_smul,he,hv,inv_inv,smul_smul,hs]

def disks : SliceDisks L where
  disk := P.disk F
  smooth i x _ := P.disk_smooth F i x
  immersion i x _ := P.disk_regular F i x
  inj i _ _ _ _ he := (P.disk_inj F he).2
  inside i _ hx := P.disk_inside F i hx
  disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    exact hij (P.disk_inj F he.symm).1
  collar := ⟨1/2,by norm_num,by norm_num,fun i x _ hr => P.disk_collar F i x hr.1⟩

end Straight

theorem slice_of_patch (F : V.Filling (fromSphere L)) (P : Patch C (pole C p)) :
    SmoothlySlice L := by
  obtain ⟨A⟩ := straighten P
    (pole_off_cap C p (by rw [norm_zero]; exact zero_le_one))
  exact ⟨A.disks F⟩

theorem slice (F : V.Filling (fromSphere L)) (C : Capped V)
    (e : C.W ≃ₘ⟮𝓡 5,𝓡 5⟯ Sphere 5) : SmoothlySlice L := by
  obtain ⟨x⟩ := ((NormedSpace.sphere_nonempty (x := (0 : E 5)) (r := 1)).mpr zero_le_one).coe_sort
  exact slice_of_patch (p := x) F (standard C _ e)

end TwoLink.External.Uncap
