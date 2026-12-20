module

public import TwoLink.External.MorseBallStart
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial and collar shifts for the two ends of the regular annulus
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height}
open SurgerySpace

variable {P : H.Center}
namespace Start

variable (S : Start P) (C : B.Collar)

variable (P) in
def inner : Set B.X := P.source ∩ H.f ⁻¹' Ioi (H.f P.x)

lemma inner_open (P : H.Center) : IsOpen (inner P) :=
  P.open_source.inter (isOpen_Ioi.preimage H.smooth.continuous)

variable (P) in
def ray (q : B.X × ℝ) : E 3 :=
  Real.sqrt (H.f q.1 + q.2 - H.f P.x) • (angle (P := P) q.1).val

lemma ray_zero {y : B.X} (hy : y ∈ inner P) : ray P (y,0) = P.read y := by
  have hn := norm_ne_zero_iff.mpr (regular hy.1 hy.2)
  change Real.sqrt (H.f y + 0 - H.f P.x) • (unit (P.read y)).val = _
  rw [add_zero,P.formula _ hy.1,add_sub_cancel_left,Real.sqrt_sq (norm_nonneg _),
    unit_val (regular hy.1 hy.2),smul_inv_smul₀ hn]

lemma ray_smooth {q : B.X × ℝ} (hy : q.1 ∈ inner P) (ht : H.f P.x < H.f q.1+q.2) :
    ContMDiffAt (timeModel 3) (𝓡 3) ∞ (ray P) q := by
  have : Fact (Module.finrank ℝ (E (2+1)) = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have hv := ((contMDiff_coe_sphere (E := E (2+1)) (n := 2)) _).comp q
    ((angle_smooth hy.1 hy.2).comp q (contMDiff_fst q : ContMDiffAt (timeModel 3) _ ∞ _ q))
  have hf : ContMDiffAt (timeModel 3) 𝓘(ℝ,ℝ) ∞
      (fun z : B.X × ℝ => H.f z.1 + z.2 - H.f P.x) q :=
    (((H.smooth.comp contMDiff_fst) q).add contMDiffAt_snd).sub contMDiffAt_const
  have hr : ContDiffAt ℝ ∞ Real.sqrt (H.f q.1 + q.2 - H.f P.x) :=
    contDiffAt_id.sqrt (sub_pos.mpr ht).ne'
  exact (hr.contMDiffAt.comp q hf).smul hv

lemma ray_near {y : B.X} (hy : y ∈ inner P) : ∀ᶠ q in 𝓝 (y,(0:ℝ)),
    q.1 ∈ inner P ∧ H.f P.x < H.f q.1 + q.2 ∧ ray P q ∈ P.target := by
  have ht : H.f P.x < H.f y + 0 := by rw [add_zero]; exact hy.2
  have hc := (ray_smooth (q := (y,0)) hy ht).continuousAt
  exact ((inner_open P).preimage continuous_fst).eventually_mem hy |>.and
    (((isOpen_lt continuous_const ((H.smooth.continuous.comp continuous_fst).add
      continuous_snd)).eventually_mem ht).and (hc.eventually
      (P.open_target.eventually_mem (by rw [ray_zero hy]; exact P.into hy.1))))

def lower : EndShift 3 H.f S.a where
  U := inner P
  opened := inner_open P
  covers _ h := ⟨S.covers _ h.le,S.gap.trans_eq h.symm⟩
  lift := {
    go := P.draw ∘ ray P
    center := fun y hy => by rw [comp_apply,ray_zero hy,P.left _ hy.1]
    smooth := fun _ hy => (ray_near hy).mono fun q hq =>
      (P.draw_smooth _ hq.2.2).comp q (ray_smooth hq.1 hq.2.1)
    change := fun _ hy => (ray_near hy).mono fun q hq => by
      rw [comp_apply,P.inv_formula hq.2.2,ray,norm_r _ (Real.sqrt_nonneg _),
        Real.sq_sqrt (sub_pos.mpr hq.2.1).le,add_sub_cancel]
  }

lemma lower_eq (w : Sphere 2) {r : ℝ} (hr : 0 < r) (hc : r < S.R.cut) :
    S.lower.lift.go (S.start w,S.R.g r-S.a) = P.draw ((S.R.scale*r) • w.val) := by
  change P.draw (Real.sqrt (H.f (S.start w) + (S.R.g r - S.a) - H.f P.x) •
    (angle (P := P) (S.start w)).val) = _
  rw [S.start_height,add_sub_cancel,S.R.near _ hc,add_sub_cancel_left,
    Real.sqrt_sq (mul_pos S.R.pos hr).le,S.angle_start]

variable (H) in
def times := _root_.interior {t : ℝ | ∀ x, H.f (B.c (x,t)) = 1-t}

variable (H) in
def outer : Set B.X := C.target ∩ C.time ⁻¹' times H

lemma outer_open (H : B.Height) : IsOpen (outer H C) :=
  ContinuousOn.isOpen_inter_preimage (fun _ hx => (C.time_smooth hx).continuousAt.continuousWithinAt)
    C.open_target isOpen_interior

def translate (q : B.X × ℝ) : Sphere 2 × ℝ := ((C.inv q.1).1,C.time q.1-q.2)

lemma translate_zero (y : B.X) : translate C (y,0) = C.inv y := by
  simp [translate,Collar.time]

lemma translate_smooth {q : B.X × ℝ} (hy : q.1 ∈ C.target) :
    ContMDiffAt (timeModel 3) RimModel ∞ (translate C) q := by
  have hm := (C.inv_smooth hy).comp q (contMDiff_fst q : ContMDiffAt (timeModel 3) _ ∞ _ q)
  exact hm.fst.prodMk (hm.snd.sub contMDiffAt_snd)

lemma translate_near {y : B.X} (hy : y ∈ outer H C) : ∀ᶠ q in 𝓝 (y,(0:ℝ)),
    q.1 ∈ outer H C ∧ translate C q ∈ C.source ∧ (translate C q).2 ∈ times H := by
  have hc := (translate_smooth C (q := (y,0)) hy.1).continuousAt
  exact ((outer_open C H).preimage continuous_fst).eventually_mem hy |>.and
    ((hc.eventually (C.open_source.eventually_mem
      (by rw [translate_zero]; exact C.inv_mem hy.1))).and
       (hc.snd.eventually (isOpen_interior.eventually_mem (by dsimp only; rw [translate_zero]; exact hy.2))))

def upper (H : B.Height) : EndShift 3 H.f 1 where
  U := outer H C
  opened := outer_open C H
  covers y h := by
    have hb := (H.boundary _).mpr h
    have ht := C.covers hb
    refine ⟨ht,?_⟩
    rw [mem_preimage,(C.boundary ht).mp hb]
    exact mem_interior_iff_mem_nhds.mpr H.rim
  lift := {
    go := B.c ∘ translate C
    center := fun y hy => by rw [comp_apply,translate_zero,C.inv_right hy.1]
    smooth := fun _ hy => (translate_near C hy).mono fun q hq =>
      (C.regular _ hq.2.1).contMDiffAt.comp q (translate_smooth C hq.1.1)
    change := fun _ hy => (translate_near C hy).mono fun q hq => by
      have he : ∀ x, H.f (B.c (x,C.time q.1)) = 1-C.time q.1 := interior_subset hq.1.2
      have hz := he (C.inv q.1).1
      rw [Collar.time,Prod.mk.eta,C.inv_right hq.1.1] at hz
      have hh : ∀ x, H.f (B.c (x,(translate C q).2)) = 1-(translate C q).2 :=
        interior_subset hq.2.2
      rw [comp_apply,hz]
      exact (hh (translate C q).1).trans (by dsimp [translate,Collar.time]; ring)
  }

lemma upper_eq (H : B.Height) (w : Sphere 2) (t : ℝ) :
    (upper C H).lift.go (B.c (w,0),t) = B.c (w,-t) := by
  change B.c ((C.inv (B.c (w,0))).1,(C.inv (B.c (w,0))).2-t) = _
  rw [C.inv_left (C.zero w),zero_sub]

end Start
end TwoLink.External.FibreBody.Height
