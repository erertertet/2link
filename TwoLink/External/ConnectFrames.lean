module

public import TwoLink.External.ConnectLinear
public import TwoLink.External.ConnectGeneric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Completing a tangent vector along an interval, relative to two frames

Sard's theorem yields a single direction in the five-space which
does not occur along the tangent line. Reflection then trivializes
the family of quotient spaces by the tangents. Interpolate in these
coordinates and lift back to five-space.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology ContDiff
open Set Function Metric MeasureTheory Filter Polar FrameTube

variable {K : Set ℝ} {v : ℝ → E 5}

lemma missing (hv : ∀ x ∈ K, ContDiffAt ℝ ∞ v x) (hk : K.Nonempty) :
    ∃ a : E 5, ‖a‖ = 1 ∧ ∀ x ∈ K, normalize (v x) ≠ a := by
  let f (p : ℝ × ℝ) := p.2 • v p.1
  let D := K ×ˢ (univ : Set ℝ)
  have hf (p : ℝ × ℝ) (hp : p ∈ D) : ContDiffAt ℝ ∞ f p :=
    contDiffAt_snd.smul ((hv _ hp.1).comp p contDiffAt_fst)
  have hh := image_null volume (by simp [Module.finrank_prod,E]) hf
  have ha : ∀ᵐ a : E 5, a ∉ f '' D := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hh
  obtain ⟨b,hb⟩ := ha.exists
  have hline (x : ℝ) (hx : x ∈ K) (t : ℝ) : t • v x ≠ b :=
    fun h => hb ⟨(x,t),⟨hx,mem_univ _⟩,h⟩
  obtain ⟨x,hx⟩ := hk
  have hb' : b ≠ 0 := by simpa [ne_comm] using hline x hx 0
  refine ⟨normalize b,normalize_unit hb',fun y hy he => ?_⟩
  apply hline y hy (‖b‖ * ‖v y‖⁻¹)
  rw [← smul_smul,show ‖v y‖⁻¹ • v y = normalize b from he,
    FrameTube.normalize,smul_inv_smul₀ (norm_ne_zero_iff.mpr hb')]

abbrev Rotation := E 5 ≃L[ℝ] E 4 × ℝ

theorem align (hv : ∀ x ∈ K, ContDiffAt ℝ ∞ v x) (hk : K.Nonempty)
    (hn : ∀ x ∈ K, v x ≠ 0) :
    ∃ T : ℝ → Rotation,
      (∀ x ∈ K, ContDiffAt ℝ ∞ (fun y => (T y).symm.toContinuousLinearMap) x) ∧
      ∀ x ∈ K, T x (v x) = (0,‖v x‖) := by
  obtain ⟨a,ha,hne⟩ := missing hv hk
  let R (x : ℝ) := swap (normalize (v x)) a
  let T := (swap a (axis 4)).trans (stack 4).symm
  refine ⟨fun x => (R x).trans T,?_,fun x hx => ?_⟩
  · intro x hx
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro z
    change ContDiffWithinAt ℝ ∞ (fun y => (R y).symm (T.symm z)) univ x
    have hi := (normalize_smooth (hn x hx)).comp x (hv x hx)
    simp only [R,swap_involutive]
    exact ((swap_smooth (hne x hx) (T.symm z)).comp (f := fun y => normalize (v y)) x hi).contDiffWithinAt
  have he : R x (normalize (v x)) = a :=
    swap_apply ((normalize_unit (hn x hx)).trans ha.symm)
  have ht : T a = (0,1) := by
    change (stack 4).symm (swap a (axis 4) a) = _
    rw [swap_apply (ha.trans (axis_unit 4).symm),axis,(stack 4).symm_apply_apply]
  have hv' : v x = ‖v x‖ • normalize (v x) :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hn x hx)) _).symm
  change T (R x (v x)) = _
  calc
    _ = T (R x (‖v x‖ • normalize (v x))) := congrArg (fun z => T (R x z)) hv'
    _ = _ := by rw [map_smul,he,map_smul,ht];simp

abbrev Frame := Cross →L[ℝ] E 5

def Transverse (w : E 5) (F : Frame) : Prop :=
  ∀ s : ℝ, ∀ z : Cross, s • w + F z = 0 → s = 0 ∧ z = 0

theorem transverse_front {w : E 5} {T : Rotation} (ht : T w = (0,‖w‖))
    (hn : w ≠ 0) (F : Frame) :
    Transverse w F ↔ Injective (front (T.toContinuousLinearMap.comp F)) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h z hz
    change (T (F z)).1 = 0 at hz
    have he : (-(T (F z)).2 / ‖w‖) • w + F z = 0 := by
      apply T.injective
      rw [map_add,map_smul,ht,map_zero]
      apply Prod.ext
      · simp [hz]
      simp [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    exact (h _ z he).2
  intro h s z he
  have he' := congrArg T he
  rw [map_add,map_smul,ht,map_zero] at he'
  have hz : z = 0 := h z (by
    change (T (F z)).1 = 0
    simpa using congrArg Prod.fst he')
  rw [hz,map_zero,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right hn,hz⟩


theorem relative_frame (hv : ∀ x ∈ K, ContDiffAt ℝ ∞ v x) (hn : ∀ x ∈ K, v x ≠ 0)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hab : a < b)
    {A B : Frame} (ha' : Transverse (v a) A) (hb' : Transverse (v b) B) :
    ∃ σ : E 3 ≃L[ℝ] E 3, ∃ Q : ℝ → Frame,
      (∀ t ∈ K, ContDiffAt ℝ ∞ Q t) ∧ (∀ t ∈ K, Transverse (v t) (Q t)) ∧
      Q a = A ∧ ∀ z, Q b z = B (twist σ z) := by
  obtain ⟨T,ht,he⟩ := align hv ⟨a,ha⟩ hn
  obtain ⟨σ,R,hr,hi,h₀,h₁⟩ := between ((transverse_front (he a ha) (hn a ha) A).mp ha')
    ((transverse_front (he b hb) (hn b hb) B).mp hb')
  let s (t : ℝ) := (t-a)/(b-a)
  let Q (t : ℝ) := (T t).symm.toContinuousLinearMap.comp (R (s t))
  have hq (t : ℝ) (z : Cross) : T t (Q t z) = R (s t) z :=
    (T t).apply_symm_apply _
  refine ⟨σ,Q,fun t h => (ht t h).clm_comp (hr.contDiffAt.comp t
    (show ContDiffAt ℝ ∞ s t from by unfold s;fun_prop)),?_,?_,?_⟩
  · intro t h
    apply (transverse_front (he _ h) (hn _ h) _).mpr
    intro x y hxy
    change (T t (Q t x)).1 = (T t (Q t y)).1 at hxy
    rw [hq,hq] at hxy
    exact hi _ hxy
  · apply ContinuousLinearMap.ext
    intro z
    apply (T a).injective
    rw [hq,show s a = 0 by simp [s],h₀]
    rfl
  intro z
  apply (T b).injective
  rw [hq,show s b = 1 from div_self (sub_pos.mpr hab).ne',h₁]
  rfl

end TwoLink.External.Meridian.Connect
