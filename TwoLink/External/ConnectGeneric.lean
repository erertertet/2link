module

public import TwoLink.External.ConnectExterior

/-!
# Relative general position for parametrized arcs

Two scalar perturbations suffice. The first separates points with
different cutoff values. The second uses the cutoff times the
parameter and also resolves all remaining singular vectors away
from the fixed part of the arc.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open scoped Topology ContDiff
open Set Function Filter Metric MeasureTheory

lemma ae_ratio {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (hd : Module.finrank ℝ A < 5) {K : Set A} {f : A → E 5} {b : A → ℝ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x) :
    ∀ᵐ v : E 5, ∀ x ∈ K, b x • v = f x → b x = 0 := by
  have hs (x : A) (hx : x ∈ {x ∈ K | b x ≠ 0}) :
      ContDiffAt ℝ ∞ (fun y => (b y)⁻¹ • f y) x :=
    ((hb x hx.1).inv hx.2).smul (hf x hx.1)
  have hn := image_null volume (by simpa [E] using hd) hs
  rw [ae_iff]
  refine measure_mono_null ?_ hn
  intro v hv
  change ¬ ∀ x ∈ K, b x • v = f x → b x = 0 at hv
  push Not at hv
  obtain ⟨x,hx,he,hb'⟩ := hv
  exact ⟨x,⟨hx,hb'⟩,(congrArg ((b x)⁻¹ • ·) he.symm).trans (inv_smul_smul₀ hb' _)⟩

lemma smooth_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x := by
  change ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y 1) x
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

variable {K : Set ℝ} {f : ℝ → E 5} {b : ℝ → ℝ}

def nudge (f : ℝ → E 5) (b : ℝ → ℝ) (v : E 5) (x : ℝ) := f x + b x • v

lemma nudge_smooth (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x) (v : E 5) (x : ℝ) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (nudge f b v) x :=
  (hf x hx).add ((hb x hx).smul contDiffAt_const)

lemma ae_nudge (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x) :
    ∀ᵐ v : E 5, (∀ x ∈ K, ∀ y ∈ K, nudge f b v x = nudge f b v y → f x = f y ∧ b x = b y) ∧
      (∀ x ∈ K, deriv (nudge f b v) x = 0 → deriv f x = 0 ∧ deriv b x = 0) := by
  have ha := ae_ratio (K := K ×ˢ K) (f := fun p => f p.2 - f p.1) (b := fun p => b p.1 - b p.2)
    (by simp [Module.finrank_prod])
    (fun p hp => ((hf _ hp.2).comp p contDiffAt_snd).sub ((hf _ hp.1).comp p contDiffAt_fst))
    (fun p hp => ((hb _ hp.1).comp p contDiffAt_fst).sub ((hb _ hp.2).comp p contDiffAt_snd))
  have hc := ae_ratio (K := K) (f := fun x => -deriv f x) (b := deriv b) (by simp)
    (fun x hx => (smooth_deriv (hf x hx)).neg) (fun x hx => smooth_deriv (hb x hx))
  filter_upwards [ha,hc] with v hv hv'
  constructor
  · intro x hx y hy h
    unfold nudge at h
    have he : (b x - b y) • v = f y - f x := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm _ (f x)]
      exact h
    have h₁ : b x = b y := sub_eq_zero.mp (hv (x,y) ⟨hx,hy⟩ he)
    rw [h₁] at h
    exact ⟨add_right_cancel h,h₁⟩
  intro x hx h
  have hd := ((hf x hx).differentiableAt (by simp)).hasDerivAt
  have he := ((hb x hx).differentiableAt (by simp)).hasDerivAt.smul_const v
  change deriv (fun t => f t + b t • v) x = 0 at h
  have h' : deriv f x + deriv b x • v = 0 := (hd.add he).deriv.symm.trans h
  have hz := hv' x hx (eq_neg_of_add_eq_zero_right h')
  simp [hz] at h'
  exact ⟨h',hz⟩


lemma small_nudge {ε : ℝ} (hε : 0 < ε) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x) (hB : ∀ x ∈ K, |b x| ≤ 2) :
    ∃ v : E 5, (∀ x ∈ K, ‖nudge f b v x - f x‖ < ε) ∧
      (∀ x ∈ K, ∀ y ∈ K, nudge f b v x = nudge f b v y → f x = f y ∧ b x = b y) ∧
      (∀ x ∈ K, deriv (nudge f b v) x = 0 → deriv f x = 0 ∧ deriv b x = 0) := by
  obtain ⟨v,hv,hn⟩ := (Sard.dense_of_ae (ae_nudge hf hb)).exists_mem_open
    isOpen_ball (nonempty_ball.mpr (half_pos hε) : (ball (0 : E 5) (ε/2)).Nonempty)
  refine ⟨v,fun x hx => ?_,hv⟩
  rw [nudge,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hB _ hx) (norm_nonneg _)).trans_lt
    (by linarith [mem_ball_zero_iff.mp hn])

theorem generic_arc {ε : ℝ} (hε : 0 < ε) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ b x) (hB : ∀ x ∈ K, |b x| ≤ 2 ∧ |x * b x| ≤ 2)
    (hi : ∀ x ∈ K, ∀ y ∈ K, b x = 0 → b y = 0 → f x = f y → x = y)
    (hd : ∀ x ∈ K, b x = 0 → deriv f x ≠ 0) :
    ∃ g : ℝ → E 5, InjOn g K ∧ (∀ x ∈ K, ContDiffAt ℝ ∞ g x) ∧
      (∀ x ∈ K, deriv g x ≠ 0) ∧ (∀ x, b x = 0 → g x = f x) ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε := by
  let a (x : ℝ) := x * b x
  have ha (x : ℝ) (hx : x ∈ K) : ContDiffAt ℝ ∞ a x := contDiffAt_id.mul (hb x hx)
  obtain ⟨u,hu,hiu,hdu⟩ := small_nudge (half_pos hε) hf hb (fun x hx => (hB x hx).1)
  let h := nudge f b u
  have hh := nudge_smooth hf hb u
  obtain ⟨v,hv,hiv,hdv⟩ := small_nudge (half_pos hε) hh ha (fun x hx => (hB x hx).2)
  refine ⟨nudge h a v,?_,nudge_smooth hh ha v,?_,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨he,h₁⟩ := hiv x hx y hy hxy
    obtain ⟨he',h₂⟩ := hiu x hx y hy he
    by_cases hz : b y = 0
    · exact hi x hx y hy (h₂.trans hz) hz he'
    change x * b x = y * b y at h₁
    rw [h₂] at h₁
    exact mul_right_cancel₀ hz h₁
  · intro x hx hz
    obtain ⟨he,h₁⟩ := hdv x hx hz
    obtain ⟨he',h₂⟩ := hdu x hx he
    have heq : deriv a x = 1 * b x + x * deriv b x :=
      ((hasDerivAt_id' x).mul ((hb x hx).differentiableAt (by simp)).hasDerivAt).deriv
    rw [heq,h₂] at h₁
    exact hd x hx (by simpa using h₁) he'
  · intro x hx
    simp [nudge,h,a,hx]
  intro x hx
  have hv' : ‖nudge h a v x - h x‖ < ε/2 := hv x hx
  have hu' : ‖h x - f x‖ < ε/2 := hu x hx
  have ht := dist_triangle (nudge h a v x) (h x) (f x)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  linarith

end TwoLink.External.Meridian.Connect
