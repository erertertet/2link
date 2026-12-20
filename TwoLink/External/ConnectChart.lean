module

public import TwoLink.External.ConnectBlend
public import TwoLink.External.ConnectCap

/-!
# A single arc chart matching both attachment charts

First choose transverse columns along the embedded arc with the
prescribed first jets at two overlap points. The freedom to change
the level coordinates at the second endpoint corrects orientation.
Two short splices then give the exact endpoint charts.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends.Arc

open scoped Topology ContDiff
open Set Function Metric Filter Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m} {A : M.Ends i}
    (B : A.Arc) {t : ℝ}

lemma left_germ (ht : t < -3/4) : B.g =ᶠ[𝓝 t] A.side A.x := by
  filter_upwards [gt_mem_nhds ht] with s hs
  exact B.left (le_of_lt hs)

lemma right_germ (ht : 3/4 < t) : B.g =ᶠ[𝓝 t] A.side A.y := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact B.right (le_of_lt hs)

lemma good_cap {x : (M.P i).Space} (hx : A.allowed x) (σ : E 3 ≃L[ℝ] E 3)
    (ht : t ∈ interval) (hn : t ≠ 0) (he : B.g =ᶠ[𝓝 t] A.side x) :
    Good (A.cap x σ) B.g t := by
  have hs := A.cap_smooth σ hx ht
  refine ⟨hs,(A.cap_center σ x t).trans he.self_of_nhds.symm,?_⟩
  exact (axis_injective_iff (hs.differentiableAt (by simp))
    (Eventually.of_forall (A.cap_center σ x))).mpr (A.cap_transverse σ hx ht hn)

lemma cap_eq_linear {x : (M.P i).Space} (hx : A.allowed x) (σ : E 3 ≃L[ℝ] E 3)
    (ht : t ∈ interval) (he : B.g =ᶠ[𝓝 t] A.side x)
    {Q : ℝ → Frame} (hq : ContDiffAt ℝ ∞ Q t) (hc : Q t = column (A.cap x σ) t) :
    fderiv ℝ (A.cap x σ) (t,0) = fderiv ℝ (linear B.g Q) (t,0) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [axis_deriv ((A.cap_smooth σ hx ht).differentiableAt (by simp))
    (Eventually.of_forall (A.cap_center σ x)),
    axis_deriv ((linear_smooth (B.smooth _ ht) hq).differentiableAt (by simp))
      (Eventually.of_forall (linear_center B.g Q)),
    linear_column (B.smooth _ ht) hq,he.deriv_eq,hc]

lemma cap_near {x : (M.P i).Space} (hx : A.allowed x) (σ : E 3 ≃L[ℝ] E 3)
    (ht : t ∈ interval) : ∀ᶠ z in 𝓝 ((t,0) : Box), ContDiffAt ℝ ∞ (A.cap x σ) z := by
  let c := (M.P i).coordinates x
  filter_upwards [A.cap_domain σ hx ht] with z hz
  exact (c.inverse.contDiffAt (c.e.open_target.mem_nhds hz)).comp z
    (f := fun p : Box => (A.model p,σ p.2.1 + (c.e x.val).2)) (by unfold model profile;fun_prop)

def band := Icc (-5/4 : ℝ) (5/4)

lemma band_sub : band ⊆ interval := Icc_subset_Icc (by norm_num) (by norm_num)

structure Chart where
  σ : E 3 ≃L[ℝ] E 3
  map : Box → E 5
  good : ∀ t ∈ interval, Good map B.g t
  near : ∀ t ∈ band, ∀ᶠ z in 𝓝 ((t,0) : Box), ContDiffAt ℝ ∞ map z
  left : ∀ z : Box, z.1 ≤ -33/40 → map z = A.cap A.x natural z
  right : ∀ z : Box, 33/40 ≤ z.1 → map z = A.cap A.y σ z

theorem chart : Nonempty B.Chart := by
  have ha : (-4/5:ℝ) ∈ interval := by norm_num [interval]
  have hb : (4/5:ℝ) ∈ interval := by norm_num [interval]
  have h₁ := B.left_germ (by norm_num : (-4/5:ℝ) < -3/4)
  have h₂ := B.right_germ (by norm_num : (3/4:ℝ) < 4/5)
  have hl := A.cap_transverse natural A.allowed_x ha (by norm_num)
  have hr := A.cap_transverse natural A.allowed_y hb (by norm_num)
  rw [← h₁.deriv_eq] at hl
  rw [← h₂.deriv_eq] at hr
  obtain ⟨σ,Q,hs,hq,hL,hR⟩ := relative_frame
    (fun t ht => smooth_deriv (B.smooth t ht)) B.regular ha hb (by norm_num) hl hr
  have hg (t : ℝ) (ht : t ∈ interval) : Good (linear B.g Q) B.g t :=
    ⟨linear_smooth (B.smooth _ ht) (hs _ ht),linear_center _ _ _,
      linear_injective (B.smooth _ ht) (hs _ ht) (hq _ ht)⟩
  have he := B.cap_eq_linear A.allowed_x natural ha h₁ (hs _ ha) hL
  obtain ⟨F,hf,hl',hr',hsF⟩ := splice (a := -33/40) (b := -31/40) ha (by norm_num) (by norm_num)
    (fun _ ht h => B.good_cap A.allowed_x natural ht (by linarith) (B.left_germ (by linarith)))
    (fun _ ht _ => hg _ ht) he
  have hR' : Q (4/5) = column (A.cap A.y σ) (4/5) := by
    apply ContinuousLinearMap.ext
    intro z
    exact (hR z).trans (A.cap_column σ A.allowed_y hb z).symm
  have he' := B.cap_eq_linear A.allowed_y σ hb h₂ (hs _ hb) hR'
  have hm : F =ᶠ[𝓝 (((4/5:ℝ),0) : Box)] linear B.g Q := by
    filter_upwards [continuousAt_fst.eventually
      (lt_mem_nhds (by norm_num : (-31/40:ℝ) < 4/5))] with z hz
    exact hr' z (le_of_lt hz)
  obtain ⟨G,hG,hG₁,hG₂,hsG⟩ := splice (a := 31/40) (b := 33/40) hb (by norm_num) (by norm_num)
    (fun _ ht _ => hf _ ht)
    (fun _ ht h => B.good_cap A.allowed_y σ ht (by linarith) (B.right_germ (by linarith)))
    (hm.fderiv_eq.trans he'.symm)
  refine ⟨⟨σ,G,hG,?_,fun z hz => (hG₁ z (by linarith)).trans (hl' z hz),hG₂⟩⟩
  intro t ht
  have hm : interval ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  filter_upwards [cap_near A.allowed_x natural (band_sub ht),cap_near A.allowed_y σ (band_sub ht),
    continuousAt_fst.eventually hm] with z hx hy hz
  exact hsG z (hsF z hx (((B.smooth _ hz).comp z contDiffAt_fst).add
    (((hs _ hz).comp z contDiffAt_fst).clm_apply contDiffAt_snd))) hy

end TwoLink.External.Meridian.Trace.Ends.Arc
