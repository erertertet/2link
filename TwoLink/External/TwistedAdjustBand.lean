module

public import TwoLink.External.TwistedMove
public import TwoLink.External.MorseAcross

/-!
# The common exterior as an identification of complete levels

Both deleted circles lie at height c. Away from this one height
the ordinary transfer therefore identifies the entire level sets.
The central product is also regular after twisted surgery.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm Twisted
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

lemma twisted_old_core (x : Sphere 1) : H.f (T.site.twisted.t.core x) = c := by
  rw [T.site.twisted_core,SurgerySpace.Tube.core,T.near _ (by simp)]
  simp

lemma twisted_new_core (x : Sphere 1) : T.twistedHeight.f (T.site.twisted.t.belt x) = c := by
  change T.twistedEdit.f (T.site.twisted.t.insert (x,0)) = c
  rw [T.twistedEdit.insert (by simp)]
  change c + T.W.δ*(Spin.plane (Spin.turn (x,0)).2).im = c
  simp [Spin.turn]

def twistedBand : Band 2 H.f T.twistedHeight.f {t : ℝ | t ≠ c} where
  e := T.site.twisted.t.commonDiff T.site.twisted.smooth rfl
  source x hx := by
    change x ∈ T.site.twisted.t.common.source
    rw [T.site.twisted.t.common_source]
    rintro ⟨a,rfl⟩
    exact hx (T.twisted_old_core a)
  target y hy := by
    change y ∈ T.site.twisted.t.common.target
    rw [T.site.twisted.t.common_target,T.site.twisted.t.keep_range]
    rintro ⟨a,rfl⟩
    exact hy (T.twisted_new_core a)
  value x hx := by
    change x ∈ T.site.twisted.t.common.source at hx
    rw [T.site.twisted.t.common_source] at hx
    exact T.twisted_transfer hx

lemma twistedBand_apply {x : B.X} (_h : H.f x ≠ c) :
    T.twistedBand.e x = T.site.twisted.t.transfer x := rfl

lemma twisted_middle_clear (x : T.site.twisted.result.X)
    (hx : T.twistedHeight.f x ∈ Icc (c-2*T.W.δ) (c+2*T.W.δ)) :
    ¬ Critical 3 T.twistedHeight.f x := by
  intro hc
  have hK : x ∈ T.site.twisted.result.K :=
    (T.twistedHeight.mem _).mpr (by linarith [hx.2,T.W.hi,T.W.pos])
  have he : x ∈ T.twistedHeight.events := ⟨hK,hc⟩
  rw [T.twisted_events] at he
  obtain ⟨y,hy,rfl⟩ := he
  erw [T.twisted_transfer (T.site.twisted.far_old (T.twistedEdit.far_of_old hy))] at hx
  exact T.W.clear _ (abs_lt.mpr ⟨by linarith [hx.1,T.W.pos],by linarith [hx.2,T.W.pos]⟩) hy.2

end TwoLink.External.FibreBody.Height.Horizontal
