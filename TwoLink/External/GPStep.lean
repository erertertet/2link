module

public import TwoLink.External.GPChart

/-!
# One step of general position

The new map can identify two points only if both the previous map
and the chosen scalar function identify them. Its differential has
the same simultaneous kernel property. No openness theorem for spaces
of embeddings or immersions is needed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {d : ℕ}

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y] [IsManifold (𝓡 5) ∞ Y]

abbrev Smooth (f : Sphere d → Y) := ContMDiff (𝓡 d) (𝓡 5) ∞ f

abbrev Scalar (a : Sphere d → ℝ) := ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ a

abbrev target (p : Y) := chartAt (E 5) p

variable {p : Y} {f g : C(Sphere d,Y)} {x : Sphere d} {u : Sphere d → E 5}

lemma smooth_in_chart (h : ContMDiffAt (𝓡 d) (𝓡 5) ∞ f x)
    (hx : f x ∈ (target p).source) :
    ContMDiffAt (𝓡 d) (𝓡 5) ∞ (target p ∘ f) x :=
  (contMDiffOn_chart.contMDiffAt ((target p).open_source.mem_nhds hx)).comp x h

lemma smooth_of_chart (hx : f x ∈ (target p).source)
    (h : ContMDiffAt (𝓡 d) (𝓡 5) ∞ (target p ∘ f) x) :
    ContMDiffAt (𝓡 d) (𝓡 5) ∞ f x := by
  have he : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (target p).symm (target p (f x)) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((target p).open_target.mem_nhds ((target p).map_source hx))
  apply (he.comp x (f := target p ∘ f) h).congr_of_eventuallyEq
  filter_upwards [f.continuous.continuousAt.eventually
    ((target p).open_source.mem_nhds hx)] with y hy
  exact ((target p).left_inv hy).symm

lemma Update.smooth (h : Update (target p) f g u) (hf : Smooth f)
    (hu : ContMDiff (𝓡 d) (𝓡 5) ∞ u) : Smooth g := by
  intro x
  by_cases hx : f x ∈ (target p).source
  · exact smooth_of_chart (h.inside x hx).1
      (((smooth_in_chart (hf x) hx).add (hu x)).congr_of_eventuallyEq (h.equation hx))
  · exact (hf x).congr_of_eventuallyEq (h.away x hx)

lemma chart_zero (hf : Smooth f) (hx : f x ∈ (target p).source)
    (w : TangentSpace (𝓡 d) x) :
    mvfderiv (𝓡 d) (target p ∘ f) x w = 0 ↔ mfderiv (𝓡 d) (𝓡 5) f x w = 0 := by
  have hc := mdifferentiable_chart (I := 𝓡 5) p
  rw [mvfderiv_comp x (hc.mdifferentiableAt hx) ((hf x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  have hi : Injective (mvfderiv (𝓡 5) (target p) (f x)) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective.comp (hc.mfderiv_injective hx)
  exact ⟨fun h => hi (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

lemma mv_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : Sphere d → F}
    (he : a =ᶠ[𝓝 x] b) : mvfderiv (𝓡 d) a x = mvfderiv (𝓡 d) b x := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  rfl

def Refines (f g : C(Sphere d,Y)) (a : Sphere d → ℝ) : Prop :=
  (∀ x y, g x = g y → f x = f y ∧ a x = a y) ∧
    ∀ x, ∀ w : TangentSpace (𝓡 d) x, mfderiv (𝓡 d) (𝓡 5) g x w = 0 →
      mfderiv (𝓡 d) (𝓡 5) f x w = 0 ∧ mvfderiv (𝓡 d) a x w = 0

variable {a : Sphere d → ℝ} {v : E 5}

lemma refine_inside (hf : Smooth f) (ha : Scalar a)
    (hv : Allowed (f ⁻¹' (target p).source) (target p ∘ f) a v)
    (h : Update (target p) f g (fun x => a x • v)) (hx : f x ∈ (target p).source)
    {w : TangentSpace (𝓡 d) x} (hw : mfderiv (𝓡 d) (𝓡 5) g x w = 0) :
    mfderiv (𝓡 d) (𝓡 5) f x w = 0 ∧ mvfderiv (𝓡 d) a x w = 0 := by
  have hu : ContMDiff (𝓡 d) (𝓡 5) ∞ (fun z => a z • v) :=
    ha.smul (contMDiff_const (c := v))
  have hh := (chart_zero (h.smooth hf hu) (h.inside x hx).1 w).mpr hw
  rw [mv_congr (h.equation hx),mvfderiv_add
    ((smooth_in_chart (hf x) hx).mdifferentiableAt (by simp))
    ((hu x).mdifferentiableAt (by simp))] at hh
  have hd : mvfderiv (𝓡 d) (fun z => a z • v) x = (mvfderiv (𝓡 d) a x).smulRight v := by
    rw [mvfderiv_fun_smul ((ha x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const,smul_zero,zero_add]
  rw [hd] at hh
  change mvfderiv (𝓡 d) (target p ∘ f) x w + mvfderiv (𝓡 d) a x w • v = 0 at hh
  have he := hv.2 x hx w hh
  rw [he,zero_smul,add_zero] at hh
  exact ⟨(chart_zero hf hx w).mp hh,he⟩


lemma refines (hf : Smooth f) (ha : Scalar a)
    (hv : Allowed (f ⁻¹' (target p).source) (target p ∘ f) a v)
    (h : Update (target p) f g (fun x => a x • v)) {K : Set (Sphere d)} (hK : IsClosed K)
    (hsub : MapsTo f K (target p).source) (hz : ∀ x ∉ K, a x = 0) :
    Refines f g a := by
  refine ⟨?_,?_⟩
  · intro x y he
    by_cases hx : f x ∈ (target p).source
    · have hy : f y ∈ (target p).source := by
        by_contra hy
        exact h.outside hy (he ▸ (h.inside x hx).1)
      have hh := ((h.inside x hx).2.symm.trans (congrArg (target p) he)).trans (h.inside y hy).2
      have he' := hv.1 x hx y hy hh
      rw [he'] at hh
      exact ⟨(target p).injOn hx hy (add_right_cancel hh),he'⟩
    · have hy : f y ∉ (target p).source :=
        fun hy => h.outside hx (he.symm ▸ (h.inside y hy).1)
      rw [(h.away x hx).eq_of_nhds,(h.away y hy).eq_of_nhds] at he
      exact ⟨he,(hz _ (fun h => hx (hsub h))).trans (hz _ (fun h => hy (hsub h))).symm⟩
  · intro x w hw
    by_cases hx : f x ∈ (target p).source
    · exact refine_inside hf ha hv h hx hw
    · have he : a =ᶠ[𝓝 x] (fun _ => 0) := eventually_of_mem
        (hK.isOpen_compl.mem_nhds (show x ∉ K from fun h => hx (hsub h))) hz
      refine ⟨?_,by rw [mv_congr he,mvfderiv_const]; rfl⟩
      rw [(h.away x hx).symm.mfderiv_eq,ContinuousLinearMap.comp_apply,hw,map_zero]

theorem step {Ω : Set (Sphere d × Y)} (ho : IsOpen Ω) (hΩ : Respects Ω f)
    (hf : Smooth f) (ha : Scalar a) {K : Set (Sphere d)} (hK : IsClosed K)
    (hsub : MapsTo f K (target p).source) (hz : ∀ x ∉ K, a x = 0)
    (hdim : d ≤ 2 := by decide) :
    ∃ g : C(Sphere d,Y), Deforms Ω f g ∧ Smooth g ∧ Refines f g a := by
  obtain ⟨δ,hδ,hpert⟩ := perturb ho hΩ hK hsub
  obtain ⟨b,hb⟩ := isCompact_range ha.continuous |>.isBounded.exists_norm_le
  have hn : ∀ᶠ v : E 5 in 𝓝 0, b * ‖v‖ < δ := by
    have hc : Continuous (fun v : E 5 => b * ‖v‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  have hg : ∀ x ∈ f ⁻¹' (target p).source, ContMDiffAt (𝓡 d) (𝓡 5) ∞ (target p ∘ f) x :=
    fun x hx => smooth_in_chart (hf x) hx
  obtain ⟨v,hv,hn'⟩ := ((mem_closure_iff_frequently.mp (allowed_dense hg ha hdim 0)).and_eventually hn).exists
  have hu : ContMDiff (𝓡 d) (𝓡 5) ∞ (fun z => a z • v) :=
    ha.smul (contMDiff_const (c := v))
  obtain ⟨g,hd,h⟩ := hpert _ hu.continuous (fun x hx => by rw [hz x hx,zero_smul])
    (fun x => by
      rw [norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hb _ ⟨x,rfl⟩) (norm_nonneg _)) hn')
  exact ⟨g,hd,h.smooth hf hu,refines hf ha hv h hK hsub hz⟩

end TwoLink.External.GP
