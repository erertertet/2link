module

public import TwoLink.External.ConnectFoot
public import TwoLink.External.ConnectSmooth

/-!
# The exact normal segments near the two ends

In each of the endpoint charts the axial normal coordinate is
one minus the square of the parameter. Its two simple zeroes will
be the attaching centers of the handle.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends

open scoped Topology ContDiff
open Function Set Filter Metric MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}
    (A : M.Ends i) {t : ℝ}

def profile (t : ℝ) : ℝ := 1 - t^2

lemma profile_small (ht : t ∈ interval) : |profile t| < 2 := by
  have h := interval_abs ht
  unfold profile
  exact abs_lt.mpr ⟨by nlinarith [sq_abs t,abs_nonneg t],by nlinarith⟩

lemma profile_pos (ht : t ∈ middle) : 0 < profile t := by
  unfold profile
  nlinarith [ht.1,ht.2]

lemma profile_deriv (t : ℝ) : HasDerivAt profile (-2*t) t := by
  simpa [profile] using! (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).fun_pow 2)

def side (x : (M.P i).Space) (t : ℝ) := endMap x (A.J (profile t,0)) 0

lemma side_proj {x : (M.P i).Space} (hx : endDomain x (A.J (profile t,0)) 0) :
    (M.P i).g (A.side x t) = A.J (profile t,0) := (end_proj hx).2

lemma side_smooth {x : (M.P i).Space} (hx : endDomain x (A.J (profile t,0)) 0) :
    ContDiffAt ℝ ∞ (A.side x) t := by
  let c := (M.P i).coordinates x
  have h := c.inverse.contDiffAt (c.e.open_target.mem_nhds hx)
  exact h.comp t (f := fun s : ℝ => (A.J (profile s,0),(0 : E 3) + (c.e x.val).2))
    (by unfold profile;fun_prop)

lemma side_immersion {x : (M.P i).Space} (hx : endDomain x (A.J (profile t,0)) 0)
    (ht : t ≠ 0) : deriv (A.side x) t ≠ 0 := by
  let c := (M.P i).coordinates x
  let G (z : E 5) := (A.J.symm ((M.P i).g z)).1
  have h₁ : ContDiffAt ℝ ∞ G (A.side x t) :=
    (A.J.symm.contDiff.contDiffAt.comp _
      ((M.P i).smooth.contDiffAt ((M.P i).opened.mem_nhds (end_proj hx).1))).fst
  have h₂ := ((A.side_smooth hx).differentiableAt (by simp)).hasDerivAt
  have h₃ := ((h₁.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t h₂
  have he : profile =ᶠ[𝓝 t] G ∘ A.side x := by
    have hc : ContinuousAt (fun s : ℝ => (A.J (profile s,0),(0 : E 3) + (c.e x.val).2)) t :=
      by unfold profile;fun_prop
    filter_upwards [hc.eventually (c.e.open_target.eventually_mem hx)] with s hs
    change profile s = (A.J.symm ((M.P i).g (A.side x s))).1
    rw [A.side_proj hs,A.J.symm_apply_apply]
  have h := (h₃.congr_of_eventuallyEq he).unique (profile_deriv t)
  intro hz
  rw [hz,map_zero] at h
  exact ht (by linarith)

lemma side_inj {x : (M.P i).Space} {s : ℝ}
    (hs : endDomain x (A.J (profile s,0)) 0)
    (ht : endDomain x (A.J (profile t,0)) 0) (h : A.side x s = A.side x t) :
    s = t ∨ s = -t := by
  have he := congrArg (M.P i).g h
  rw [A.side_proj hs,A.side_proj ht] at he
  have h₁ : profile s = profile t := congrArg Prod.fst (A.J.injective he)
  unfold profile at h₁
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : s^2 = t^2)

end TwoLink.External.Meridian.Trace.Ends
