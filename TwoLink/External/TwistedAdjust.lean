module

public import TwoLink.External.TwistedAdjustBand
public import TwoLink.External.TwistedAdjustFamily
public import TwoLink.External.TrackScale

/-!
# Prescribed downward twist through the regular band

Precompose the explicit product chart by a smooth, height-preserving
isotopy of its domain. This matches the prescribed profile at the top,
leaving the bottom unchanged. Scaling gives a track in absolute height.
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

theorem twist_across {D : Y.Space ≃ₘ⟮𝓡 2,𝓡 2⟯ Y.Space}
    (hs : T.s = -1) (hD : T.Z.Dehn D (-1)) (U : Curve.Tube Y.Space) :
    Across T.twistedHeight.f (c-2*T.W.δ) (c+2*T.W.δ)
      (fun u => T.site.twisted.t.transfer (T.W.move (D (U.core u),-2)))
      (fun u => T.site.twisted.t.transfer (T.W.move (U.core u,2))) := by
  obtain ⟨D₀,hD₀,⟨M⟩⟩ := T.twisted_motion hs
  obtain ⟨F,hf,h₀,h₁⟩ := hD.interpolate T.smooth hD₀
  let g := M.go ∘ F
  have hl (q : Y.Space × ℝ) (hq : |q.2| < 3) :
      IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ g q :=
    (F.isLocalDiffeomorph q).comp _ _ (M.localD _ (by rwa [hf]))
  have hv (q : Y.Space × ℝ) (hq : |q.2| < 3) :
      T.twistedHeight.f (g q) = c + T.W.δ*q.2 := by
    rw [show g q = M.go (F q) from rfl,M.value _ (by rwa [hf]),hf]
  have hi : InjOn g (univ ×ˢ Ioo (-3:ℝ) 3) := by
    have hm : MapsTo F (univ ×ˢ Ioo (-3:ℝ) 3) (univ ×ˢ Ioo (-3:ℝ) 3) :=
      fun q hq => ⟨mem_univ _,by rw [hf];exact hq.2⟩
    exact fun _ hp _ hq he => F.injective (M.inj (hm hp) (hm hq) he)
  have hu (w : T.site.twisted.result.X) (hw : |T.twistedHeight.f w - c| ≤ 2*T.W.δ) :
      ∃ q, |q.2| < 3 ∧ g q = w := by
    obtain ⟨q,hq,he⟩ := M.full w hw
    refine ⟨F.symm q,?_,?_⟩
    · rwa [← hf (F.symm q),F.apply_symm_apply]
    · rw [show g _ = M.go (F (F.symm q)) from rfl,F.apply_symm_apply,he]
  let G := Track.scale (n := 2) c T.W.δ T.W.pos g hl hv hi hu
  apply G.across (by linarith [T.W.pos])
    (T.twistedHeight.compact_band _ (by linarith [T.W.hi,T.W.pos])) T.twisted_middle_clear
  intro u
  refine ⟨D (U.core u),?_,?_⟩
  · have he : ((c-2*T.W.δ)-c)/T.W.δ = -2 :=
      (div_eq_iff T.W.pos.ne').mpr (by ring)
    change M.go (F (D (U.core u),((c-2*T.W.δ)-c)/T.W.δ)) = _
    rw [he,h₀]
    exact M.start _ (by norm_num) (by norm_num)
  · have he : ((c+2*T.W.δ)-c)/T.W.δ = 2 :=
      (div_eq_iff T.W.pos.ne').mpr (by ring)
    change M.go (F (D (U.core u),((c+2*T.W.δ)-c)/T.W.δ)) = _
    rw [he,h₁,M.finish _ (by norm_num) (by norm_num)]
    simp only [Diffeomorph.symm_apply_apply]
    rfl

end TwoLink.External.FibreBody.Height.Horizontal
