module

public import TwoLink.External.RelativeSmooth
public import TwoLink.External.SardRegular

/-!
# Relative transversality to the origin

After smoothing, perturb by the square of a cutoff times a constant
vector p. Where the cutoff is nonzero apply Sard to the map divided
by that square. At every zero of the cutoff the perturbation and its
first differential both vanish.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RelativeSmooth

open scoped ContDiff Topology
open Function Set Filter Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {b : E → ℝ} {x : E} {p : F} {U V W K : Set E} {ε : ℝ}

def tilt (f : E → F) (b : E → ℝ) (p : F) (x : E) := f x - (b x)^2 • p

lemma tilt_derivative_zero (hf : DifferentiableAt ℝ f x)
    (hb : DifferentiableAt ℝ b x) (hz : b x = 0) :
    fderiv ℝ (tilt f b p) x = fderiv ℝ f x := by
  have hd := hf.hasFDerivAt.sub ((hb.hasFDerivAt.pow 2).smul_const p)
  rw [show fderiv ℝ (tilt f b p) x = _ from hd.fderiv]
  simp [hz]

lemma tilt_derivative_ne (hf : DifferentiableAt ℝ f x)
    (hb : DifferentiableAt ℝ b x) (hz : b x ≠ 0) (he : tilt f b p x = 0) :
    let g := fun y => ((b y)^2)⁻¹ • f y
    g x = p ∧ fderiv ℝ (tilt f b p) x = (b x)^2 • fderiv ℝ g x := by
  intro g
  have hg : g x = p := by
    unfold tilt at he
    unfold g
    rw [sub_eq_zero.mp he,inv_smul_smul₀ (pow_ne_zero _ hz)]
  refine ⟨hg,?_⟩
  have hd : DifferentiableAt ℝ g x := ((hb.pow 2).inv (pow_ne_zero _ hz)).smul hf
  have ht : tilt f b p =ᶠ[𝓝 x] (fun y => (b y)^2) • (fun y => g y - p) := by
    filter_upwards [hb.continuousAt.eventually_ne hz] with y hy
    change f y - (b y)^2 • p = (b y)^2 • (((b y)^2)⁻¹ • f y - p)
    rw [smul_sub,smul_inv_smul₀ (pow_ne_zero _ hy)]
  rw [ht.fderiv_eq,((hb.hasFDerivAt.pow 2).smul (hd.hasFDerivAt.sub_const p)).fderiv,
    hg,sub_self,ContinuousLinearMap.smulRight_zero,add_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem tilt_regular (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hb : ContDiff ℝ ∞ b) (hr : ∀ x ∈ U, b x = 0 → f x = 0 → Surjective (fderiv ℝ f x))
    (hε : 0 < ε) : ∃ p : F, ‖p‖ < ε ∧ Sard.Regular (tilt f b p) U 0 := by
  let g := fun y => ((b y)^2)⁻¹ • f y
  let D := U ∩ {x | b x ≠ 0}
  have ho : IsOpen D := hu.inter (isOpen_ne_fun hb.continuous continuous_const)
  have hg : ContDiffOn ℝ ∞ g D :=
    (((hb.pow 2).contDiffOn (s := D)).inv (fun _ hx => pow_ne_zero _ hx.2)).smul
      (hf.mono inter_subset_left)
  obtain ⟨p,hp,hs⟩ := (Sard.dense_regular ho hg).inter_open_nonempty (ball 0 ε) isOpen_ball
    ⟨0,mem_ball_self hε⟩
  refine ⟨p,by simpa using hp,?_⟩
  intro x hx he
  have hd := (hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hd' := hb.differentiable (by simp) x
  by_cases hz : b x = 0
  · rw [tilt_derivative_zero hd hd' hz]
    exact hr x hx hz (by simpa [tilt,hz] using he)
  obtain ⟨hgx,hdx⟩ := tilt_derivative_ne hd hd' hz he
  intro z
  obtain ⟨w,hw⟩ := hs x ⟨hx,hz⟩ hgx (((b x)^2)⁻¹ • z)
  refine ⟨w,?_⟩
  change fderiv ℝ g x w = _ at hw
  rw [hdx]
  change (b x)^2 • fderiv ℝ g x w = z
  rw [hw,smul_inv_smul₀ (pow_ne_zero _ hz)]

/-- A small relative change with a regular zero locus near K. -/
structure Refinement (U V K : Set E) (f g : E → F) (ε : ℝ) : Prop where
  continuous : ContinuousOn g U
  close : ∀ x, ‖g x - f x‖ < ε
  localized : ∃ C, IsCompact C ∧ C ⊆ V ∧ EqOn g f Cᶜ
  regular : ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ g O ∧ Sard.Regular g O 0

theorem refine_map (hu : IsOpen U) (hf : ContinuousOn f U) (hv : IsOpen V) (hvu : V ⊆ U)
    (hw : IsOpen W) (hwu : W ⊆ U) (hs : ContDiffOn ℝ ∞ f W) (hr : Sard.Regular f W 0)
    (hk : IsCompact K) (h : K ⊆ V ∪ W) (hε : 0 < ε) :
    ∃ g : E → F, Refinement U V K f g ε := by
  obtain ⟨q,C,O,hc,hcv,he,hq,ha,ho,hko,how,hqs⟩ :=
    smooth hu hf hv hvu hw hs hk h (half_pos hε)
  obtain ⟨D,b,hD,hd,hb,hi,hz,hb'⟩ := cutoff hc hv hcv
  have hbC (x : E) (hx : x ∈ C) : b x = 1 := interior_subset (hi hx)
  have hcd : C ⊆ D := by
    intro x hx
    by_contra hn
    exact zero_ne_one ((hz x hn).symm.trans (hbC x hx))
  have hr' (x : E) (hx : x ∈ O) (hb : b x = 0) (hq : q x = 0) :
      Surjective (fderiv ℝ q x) := by
    have hn : x ∉ C := fun hc => zero_ne_one (hb.symm.trans (hbC x hc))
    have ha : q =ᶠ[𝓝 x] f := by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy using he hy
    rw [ha.fderiv_eq]
    exact hr x ((how hx).resolve_left hn) ((he hn).symm.trans hq)
  obtain ⟨p,hp,hreg⟩ := tilt_regular ho hqs hb hr' (half_pos hε)
  refine ⟨tilt q b p,hq.sub (((hb.pow 2).continuous.smul continuous_const).continuousOn),
    ?_,⟨D,hD,hd,?_⟩,O,ho,hko,how.trans (union_subset (hcv.trans hvu) hwu),?_,hreg⟩
  · intro x
    have hl : (b x)^2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _,pow_le_one₀ (hb' x).1 (hb' x).2⟩
    have hq' : ‖tilt q b p x - q x‖ < ε/2 := by
      rw [tilt,sub_right_comm,sub_self,zero_sub,norm_neg]
      exact cutoff_bound hl hp
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q x) _).trans_lt
      ((add_lt_add hq' (ha x)).trans_eq (add_halves ε))
  · intro x hx
    have hn : x ∉ C := fun h => hx (hcd h)
    simp [tilt,hz x hx,he hn]
  exact hqs.sub (((hb.pow 2).smul contDiff_const).contDiffOn)

end TwoLink.External.RelativeSmooth
