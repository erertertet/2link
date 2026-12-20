module

public import TwoLink.External.TwistedMotion
public import TwoLink.External.CurveLocal

/-!
# Comparing the torus chart with the full regular band

On the central part of the band the chart is exactly the original
collar evaluated at the normalized height. A point outside the
annulus cannot lie in the image of the surgery chart.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

def band (z : Patch 1 1) : Y.Space × ℝ :=
  Prod.map T.Z.map id (Spin.split T.s T.nonzero z)

lemma band_eq (z : Patch 1 1) :
    T.band z = (T.Z.map (z.1,T.s*(Spin.plane z.2).re),(Spin.plane z.2).im) := rfl

lemma band_local : IsLocalDiffeomorph (Model 1 1) (timeModel 2) ∞ T.band := fun z =>
  ((Spin.split T.s T.nonzero).isLocalDiffeomorph z).comp _ _
    (product_local (T.smooth _) (identity_local _ _))

lemma band_inj : Injective T.band :=
  (T.Z.emb.injective.prodMap injective_id).comp (Spin.split T.s T.nonzero).injective

lemma band_range (q : Y.Space × ℝ) : q ∈ range T.band ↔ q.1 ∈ range T.Z.map := by
  constructor
  · rintro ⟨z,rfl⟩
    exact mem_range_self _
  rintro ⟨z,hz⟩
  obtain ⟨u,he⟩ := (Spin.split T.s T.nonzero).surjective (z,q.2)
  change Spin.split T.s T.nonzero u = (z,q.2) at he
  exact ⟨u,by rw [band,he];exact Prod.ext hz rfl⟩

lemma move_band (z : Patch 1 1) (hz : |(T.band z).2| ≤ 3) :
    T.W.move (T.band z) = T.map z := by
  rw [Window.move,map,comp_apply,T.place_eq,T.band_eq,T.time_near (t := (Spin.plane z.2).im) hz]

lemma old_band {z : Patch 1 1} : T.map z ∈ T.site.twisted.t.old ↔ z.2 ≠ 0 := by
  let u := Spin.turnDiffeo.symm z
  have he : Spin.turn u = z := Spin.turnDiffeo.apply_symm_apply _
  have hm : T.site.twisted.t.map u = T.map z := congrArg T.map he
  rw [← hm,T.site.twisted.t.map_mem_old,← norm_ne_zero_iff,← Spin.turn_norm,he,norm_ne_zero_iff]

lemma move_off {q : Y.Space × ℝ} (hq : |q.2| < 8) (ho : q.1 ∉ range T.Z.map) :
    T.W.move q ∉ range T.site.twisted.t.map := by
  rw [T.site.twisted_range]
  rintro ⟨z,he⟩
  have hm : (q.1,T.W.δ*q.2) ∈ univ ×ˢ ball 0 (8*T.W.δ) :=
    ⟨mem_univ _,by simpa [mem_ball,Real.norm_eq_abs] using T.W.small hq⟩
  have hp := T.W.inj (T.place_mem z) hm he
  exact ho ⟨_,congrArg Prod.fst hp⟩

lemma old_off {q : Y.Space × ℝ} (hq : |q.2| < 8) (ho : q.1 ∉ range T.Z.map) :
    T.W.move q ∈ T.site.twisted.t.old :=
  fun ⟨x,hx⟩ => T.move_off hq ho ⟨(x,0),hx⟩

lemma time_inner {t : ℝ} (ht : |T.time t| ≤ 2*T.W.δ) : |t| < 3 := by
  have h₁ := T.time_near (t := 3) (by norm_num)
  have h₂ := T.time_near (t := -3) (by norm_num)
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  exact abs_lt.mpr ⟨T.time_strict.lt_iff_lt.mp (by linarith [T.W.pos]),
    T.time_strict.lt_iff_lt.mp (by linarith [T.W.pos])⟩

end TwoLink.External.FibreBody.Height.Horizontal
