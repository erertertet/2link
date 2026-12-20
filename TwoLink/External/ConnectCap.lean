module

public import TwoLink.External.ConnectColumn
public import TwoLink.External.ConnectArc

/-!
# Five-dimensional endpoint charts

The two normal coordinates are the profile and a real coordinate
transverse to the joining arc. The coordinates in the three-level
can be changed freely without affecting the marking.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends

open scoped Topology ContDiff
open Function Set Filter Metric MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}
    (A : M.Ends i) {x : (M.P i).Space} {t : ℝ}

def model (z : Box) := A.J (profile z.1,z.2.2)

def cap (x : (M.P i).Space) (σ : E 3 ≃L[ℝ] E 3) (z : Box) :=
  endMap x (A.model z) (σ z.2.1)

def allowed (x : (M.P i).Space) : Prop :=
  ∀ s : ℝ, |s| ≤ 2 → endDomain x (A.J (s,0)) 0

lemma allowed_x : A.allowed A.x := fun t ht => (A.left t ht).1
lemma allowed_y : A.allowed A.y := fun t ht => (A.right t ht).1

variable (σ : E 3 ≃L[ℝ] E 3)

lemma cap_center (x : (M.P i).Space) (t : ℝ) :
    A.cap x σ (t,0) = A.side x t := by simp [cap,side,model]

lemma cap_domain (hx : A.allowed x) (ht : t ∈ interval) :
    ∀ᶠ z in 𝓝 ((t,0) : Box), endDomain x (A.model z) (σ z.2.1) := by
  let c := (M.P i).coordinates x
  let G (z : Box) := (A.model z,σ z.2.1 + (c.e x.val).2)
  have hc : Continuous G := by unfold G model profile;fun_prop
  have h : G (t,0) ∈ c.e.target := by
    change endDomain x (A.J (profile t,0)) (σ 0)
    rw [map_zero]
    exact hx _ (profile_small ht).le
  exact hc.continuousAt.eventually (c.e.open_target.eventually_mem h)

lemma cap_smooth (hx : A.allowed x) (ht : t ∈ interval) :
    ContDiffAt ℝ ∞ (A.cap x σ) (t,0) := by
  let c := (M.P i).coordinates x
  have hd := (A.cap_domain σ hx ht).self_of_nhds
  exact (c.inverse.contDiffAt (c.e.open_target.mem_nhds hd)).comp (t,(0:Cross))
    (f := fun z : Box => (A.model z,σ z.2.1 + (c.e x.val).2)) (by unfold model profile;fun_prop)

lemma cap_value (hx : A.allowed x) (ht : t ∈ interval) :
    ∀ᶠ z in 𝓝 ((t,0) : Box), M.f (A.cap x σ z) = disk M.a i (A.model z) :=
  (A.cap_domain σ hx ht).mono fun _ hz => end_value hz

lemma cap_transverse (hx : A.allowed x) (ht : t ∈ interval) (hn : t ≠ 0) :
    Transverse (deriv (A.side x) t) (column (A.cap x σ) t) := by
  let c := (M.P i).coordinates x
  let D (z : E 5) := (σ.symm ((c.e z).2 - (c.e x.val).2),(A.J.symm (c.e z).1).2)
  let F := A.cap x σ
  have hs := (A.cap_smooth σ hx ht).differentiableAt (by simp)
  have hd := A.cap_domain σ hx ht
  have hc : DifferentiableAt ℝ c.e (F (t,0)) :=
    (c.direct.contDiffAt (c.e.open_source.mem_nhds
      (c.e.map_target hd.self_of_nhds))).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ D (F (t,0)) := by unfold D;fun_prop
  have he : ∀ᶠ z in 𝓝 ((t,0) : Box), D (F z) = z.2 := by
    filter_upwards [hd] with z hz
    have hh : c.e (F z) = (A.model z,σ z.2.1 + (c.e x.val).2) := c.e.right_inv hz
    unfold D
    rw [hh]
    simp [model]
  have h₁ := (hD.hasFDerivAt.comp _ hs.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq he)
  rw [← axis_injective_iff hs (Eventually.of_forall (A.cap_center σ x))]
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h₂ := DFunLike.congr_fun h₁ z
  rw [ContinuousLinearMap.comp_apply,hz,map_zero] at h₂
  change 0 = z.2 at h₂
  rw [axis_deriv hs (Eventually.of_forall (A.cap_center σ x)),← h₂,map_zero,add_zero] at hz
  exact Prod.ext ((smul_eq_zero.mp hz).resolve_right
    (A.side_immersion (hx _ (profile_small ht).le) hn)) h₂.symm

def natural := ContinuousLinearEquiv.refl ℝ (E 3)

lemma cap_column (hx : A.allowed x) (ht : t ∈ interval) (z : Cross) :
    column (A.cap x σ) t z = column (A.cap x natural) t (twist σ z) :=
  column_twist σ ((A.cap_smooth natural hx ht).differentiableAt (by simp)) z

end TwoLink.External.Meridian.Trace.Ends
