module

public import TwoLink.External.MorseOrderMask

/-!
# Blending nested cutoffs

Where the lower cutoff varies the upper one already vanishes. Where the
upper varies the lower is still one. Thus the two derivative inequalities
can be tested on a single upward curve.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}
variable {b e : X → ℝ}
variable {a c d : ℝ} {U : Set ℝ}

open Real

def blend (u : ℝ → ℝ) (f b e : X → ℝ) (x : X) :=
  (1-u (f x))*b x + u (f x)*e x

variable {u : ℝ → ℝ}

omit [TopologicalSpace X] in
lemma blend_bound (hu : u (f x) ∈ Icc 0 1) (hb : b x ∈ Icc 0 1) (he : e x ∈ Icc 0 1) :
    blend u f b e x ∈ Icc 0 1 := by
  have hp := sub_nonneg.mpr hu.2
  exact ⟨add_nonneg (mul_nonneg hp hb.1) (mul_nonneg hu.1 he.1),
    (add_le_add (mul_le_of_le_one_right hp hb.2) (mul_le_of_le_one_right hu.1 he.2)).trans_eq
      (sub_add_cancel _ _)⟩

lemma blend_smooth (hu : ContDiff ℝ ∞ u) (hf : Smooth n f)
    (hb : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ b x) (he : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ e x) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (blend u f b e) x := by
  have hs := (hu.contMDiff.comp hf) x
  have hc : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun _ => (1:ℝ)) x := contMDiffAt_const
  exact ((hc.sub hs).smul hb).add (hs.smul he)

lemma blend_along (L : Direction n f x) {j k : ℝ}
    (hu : ContDiff ℝ ∞ u) (hm : Monotone u) (ht : u (f x) ∈ Icc 0 1)
    (hj : j ≤ 0) (hk : k ≤ 0) (hb : HasDerivAt (b ∘ L.path) j 0)
    (he : HasDerivAt (e ∘ L.path) k 0) (h : e x ≤ b x) :
    Descends n f (blend u f b e) x := by
  have hw := (hu.differentiable (by simp) (f x)).hasDerivAt.comp_of_eq 0 L.deriv
    (by simp [L.zero])
  have hd := (((hw.const_sub 1).mul hb).add (hw.mul he))
  refine ⟨L,_,?_,hd⟩
  simp only [comp_apply,L.zero,mul_one]
  have hn : 0 ≤ deriv u (f x) := hm.deriv_nonneg
  linarith [mul_le_mul_of_nonneg_left h hn,mul_nonpos_of_nonneg_of_nonpos ht.1 hk,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hj]

def FitsAt (b e : X → ℝ) (x : X) : Prop :=
  (∀ᶠ z in 𝓝 x, b z = 1) ∨ (∀ᶠ z in 𝓝 x, e z = 0)

lemma FitsAt.near (h : FitsAt b e x) : ∀ᶠ y in 𝓝 x, FitsAt b e y := by
  rcases h with h|h
  · exact h.eventually_nhds.mono fun _ hy => Or.inl hy
  exact h.eventually_nhds.mono fun _ hy => Or.inr hy

lemma FitsAt.descends (h : FitsAt b e x)
    (hu : ContDiff ℝ ∞ u) (hm : Monotone u) (ht : u (f x) ∈ Icc 0 1)
    (hb : b x ∈ Icc 0 1) (he : e x ∈ Icc 0 1)
    (db : Descends n f b x) (de : Descends n f e x) :
    Descends n f (blend u f b e) x := by
  rcases h with h|h
  · obtain ⟨L,k,hk,hd⟩ := de
    have hc := L.smooth.continuousAt.tendsto
    rw [L.zero] at hc
    exact blend_along L hu hm ht le_rfl hk
      ((hasDerivAt_const _ 1).congr_of_eventuallyEq (hc.eventually h)) hd
      (he.2.trans_eq h.self_of_nhds.symm)
  obtain ⟨L,j,hj,hd⟩ := db
  have hc := L.smooth.continuousAt.tendsto
  rw [L.zero] at hc
  exact blend_along L hu hm ht hj le_rfl hd
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (hc.eventually h))
    (h.self_of_nhds.trans_le hb.1)

lemma FitsAt.extend_band (hf : Continuous f) (hk : IsCompact (f ⁻¹' Icc c d)) (h : c < d)
    (hp : ∀ y, f y = c → FitsAt b e y) :
    ∃ t ∈ Ioo c d, ∀ y, f y ∈ Icc c t → FitsAt b e y := by
  have hh : ∀ᶠ t in 𝓝 c, ∀ y ∈ f ⁻¹' Icc c d, f y ≤ t → FitsAt b e y := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    rcases hy.1.eq_or_lt with he|hl
    · exact (continuousAt_snd.eventually (hp _ he.symm).near).mono fun _ hz _ => hz
    exact ((isOpen_lt continuous_fst (hf.comp continuous_snd)).eventually_mem hl).mono
      fun _ hz h' => (hz.not_ge h').elim
  obtain ⟨t,ht,hh'⟩ := ((show ∀ᶠ t in 𝓝[>] c, t ∈ Ioo c d from Ioo_mem_nhdsGT h).and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,fun y hy => hh' _ ⟨hy.1,hy.2.trans ht.2.le⟩ hy.2⟩

end TwoLink.External.Morse
