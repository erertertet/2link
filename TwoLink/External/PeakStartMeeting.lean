module

public import TwoLink.External.PeakMatch
public import TwoLink.External.MorsePeakSard
public import TwoLink.External.LevelSurface

/-!
# A transverse meeting on an intermediate regular level

Transport the two marked circles into the same surface. An isotopy
moves the second circle to general position. Insert its inverse in
the upper passage to retain the prescribed attaching circle.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {x y : B.X} {ι : B.X → ℕ}
  {a b c : ℝ} {k l : ℕ}

variable {A : Stage H.f 1 2} {D : Stage H.f 2 1}

theorem transverse_meeting (h : A.Consecutive D) (Y : Level 2 H.f c)
    (hl : H.f A.x+A.d < c) (hu : c < H.f D.x-D.d)
    (hT : IsPreconnected A.beltCurve.traceᶜ) (hU : IsPreconnected D.attachCurve.traceᶜ) :
    ∃ T U : Curve.Tube Y.Space, Meeting A D Y T U ∧ (T.trace ∩ U.trace).Finite ∧
      IsPreconnected T.traceᶜ ∧ IsPreconnected U.traceᶜ := by
  have hb : H.f D.x-D.d ≤ 1 := by linarith [D.positive,h.high]
  have hc := hu.le.trans hb
  have ha := hl.le.trans hc
  obtain ⟨L⟩ := H.end_shift ha A.B
  obtain ⟨P⟩ := H.end_shift hc Y
  obtain ⟨R⟩ := H.end_shift hb D.A
  have hr (z : B.X) (hz : H.f z ∈ Icc (H.f A.x+A.d) c) :=
    h.regular z ⟨hz.1,hz.2.trans hu.le⟩
  have hs (z : B.X) (hz : H.f z ∈ Icc c (H.f D.x-D.d)) :=
    h.regular z ⟨hl.le.trans hz.1,hz.2⟩
  obtain ⟨Q⟩ := Passage.exists_passage A.B Y L P hl (H.compact_band _ hc) hr
  obtain ⟨S⟩ := Passage.exists_passage Y D.A P R hu (H.compact_band _ hb) hs
  let T := A.beltCurve.push Q.e
  let U := D.attachCurve.push S.e.symm
  have ht : T.Smooth := A.beltCurve_smooth.push _
  have hv : U.Smooth := D.attachCurve_smooth.push _
  obtain ⟨I,h₀,hm,hi,hh,hf⟩ := Passage.perturb Y ht hv
  let J : Passage.Motion Y := fun t => (I t).symm
  have hJ (u : Y.Space) : J 0 u = u :=
    (congrArg (I 0).symm (h₀ u).symm).trans ((I 0).symm_apply_apply _)
  let S' := S.twist J hJ hi hm
  have he : S'.e = (I 1).symm.trans S.e := S.twist_e J hJ hi hm
  have h₁ : IsPreconnected T.traceᶜ := A.beltCurve.push_free Q.e hT
  have h₂ : IsPreconnected U.traceᶜ := D.attachCurve.push_free S.e.symm hU
  refine ⟨T,U.push (I 1),⟨ht,hv.push _,hh,?_,?_⟩,hf,h₁,U.push_free _ h₂⟩
  · exact Q.across (H.compact_band _ hc) hr (fun u => ⟨A.beltCurve.core u,rfl,rfl⟩)
  apply S'.across (H.compact_band _ hb) hs
  intro u
  refine ⟨(U.push (I 1)).core u,rfl,?_⟩
  rw [he,Curve.Tube.push_core]
  change D.A.incl (S.e ((I 1).symm (I 1 (S.e.symm (D.attachCurve.core u))))) = _
  rw [Diffeomorph.symm_apply_apply,Diffeomorph.apply_symm_apply]
  rfl

end TwoLink.External.FibreBody.Height
