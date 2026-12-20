module

public import TwoLink.External.MorsePatch

/-!
# Relative Morse approximation on a compact subset

A finite family of supported chart perturbations gives a single
parameter space. Almost every parameter works simultaneously on all
chart cores. On the compact complement of the cores a sufficiently
small perturbation creates no critical points.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold Classical
open Function Set Filter Metric Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    [IsManifold (𝓡 n) ∞ X] {U K : Set X} {f : X → ℝ}
    {ι : Type} [Fintype ι] (A : ι → Patch n U) (hf : Smooth n f)

def perturb : Family n X (ι → Dual n) where
  map t x := f x + ∑ i, t i ((A i).coord x)
  smooth t := by
    apply hf.add
    exact ContMDiff.sum fun i _ => (t i).contDiff.contMDiff.comp (A i).smooth
  joint p z hz t := by
    apply ((local_smooth hf hz).comp (z,t) contDiffAt_fst).add
    apply ContDiffAt.sum
    intro i _
    have hc : ContDiffAt ℝ ∞ ((A i).coord ∘ (chart n p).symm) z :=
      contMDiffAt_iff_contDiffAt.mp <| ((A i).smooth _).comp z
        (contMDiffOn_chart_symm.contMDiffAt ((chart n p).open_target.mem_nhds hz))
    exact ((contDiffAt_apply ℝ (fun _ : ι => Dual n) i t).comp (z,t) contDiffAt_snd).clm_apply
      (hc.comp _ contDiffAt_fst)

lemma perturb_zero : (perturb A hf).map 0 = f := by
  funext x
  simp [perturb]

lemma perturb_fixed (t : ι → Dual n) {x : X} (hx : x ∉ U) :
    (perturb A hf).map t =ᶠ[𝓝 x] f := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, (A i).coord y = 0 := eventually_all.mpr fun i => (A i).zero x hx
  filter_upwards [he] with y hy
  simp [perturb,hy]

abbrev single (n : ℕ) (i : ι) : Dual n →L[ℝ] (ι → Dual n) :=
  ContinuousLinearMap.single ℝ (fun _ => Dual n) i

lemma perturb_add (i : ι) (t : ι → Dual n) (w : Dual n) (x : X) :
    (perturb A hf).map (t + single n i w) x = (perturb A hf).map t x + w ((A i).coord x) := by
  change f x + ∑ j, (t j ((A j).coord x) + single n i w j ((A j).coord x)) =
    f x + (∑ j, t j ((A j).coord x)) + w ((A i).coord x)
  rw [Finset.sum_add_distrib,← add_assoc]
  congr 1
  change ∑ j, ((Pi.single i w : ι → Dual n) j) ((A j).coord x) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  simp

lemma perturb_grad (i : ι) (z : E n) (hz : z ∈ (A i).localCore)
    (t : ι → Dual n) (w : Dual n) :
    (perturb A hf).grad (A i).p (z,t + single n i w) =
      (perturb A hf).grad (A i).p (z,t) + w := by
  let e := chart n (A i).p
  have he : (perturb A hf).map (t + single n i w) ∘ e.symm =ᶠ[𝓝 z]
      fun y => ((perturb A hf).map t ∘ e.symm) y + w y := by
    filter_upwards [(A i).local_formula hz] with y hy
    simp only [comp_apply,perturb_add,e,hy]
  have hd := (local_smooth ((perturb A hf).smooth t) ((A i).target hz)).differentiableAt (by simp)
  exact he.fderiv_eq.trans (hd.hasFDerivAt.add w.hasFDerivAt).fderiv

lemma dense_perturb : Dense {t : ι → Dual n | ∀ i,
    Sard.Regular (gradient n ((perturb A hf).map t) (A i).p) (A i).localCore 0} :=
  dense_slices (F := fun i => (perturb A hf).grad (A i).p) (J := single n)
    (V := fun i => (A i).localCore)
    (fun i _ hz t => (perturb A hf).grad_smooth ((A i).target hz) t)
    (perturb_grad A hf)

variable [T2Space X] [SecondCountableTopology X]

include hf in
theorem approximate (hk : IsCompact K) (hu : IsOpen U) (hs : points n f K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, Smooth n g ∧ (∀ x ∉ U, g =ᶠ[𝓝 x] f) ∧
      (∀ x ∈ K, |g x - f x| < ε) ∧ MorseOn n g K := by
  obtain ⟨J,hj⟩ := patch_cover (n := n) hu (hk.inter_right (critical_closed hf)) hs
  let A (i : J) := i.val
  let F := perturb A hf
  let V := ⋃ i : J, (A i).core
  have ho : IsOpen V := isOpen_iUnion fun i => (A i).open_core
  have he : F.map 0 = f := perturb_zero A hf
  have ha : ∀ x ∈ K ∩ Vᶜ, ¬ Critical n (F.map 0) x := by
    rw [he]
    exact fun x hx hc => hx.2 (hj ⟨hx.1,hc⟩)
  have hc := F.close (t := 0) hk hf.continuous (ε := ε)
    (by intro x _; simp only [he,sub_self,abs_zero]; exact hε)
  obtain ⟨W,hw,ho',hm⟩ := _root_.mem_nhds_iff.mp (hc.and (F.avoid (hk.inter_right ho.isClosed_compl) ha))
  obtain ⟨t,ht,hw'⟩ := (dense_perturb A hf).exists_mem_open ho' ⟨0,hm⟩
  obtain ⟨hc',ha'⟩ := hw hw'
  refine ⟨F.map t,F.smooth t,fun x hx => perturb_fixed A hf t hx,hc',?_⟩
  rintro x ⟨hx,hx'⟩
  have hv : x ∈ V := by
    by_contra hn
    exact ha' x ⟨hx,hn⟩ hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hv
  exact ⟨(A i).p,hi.1,ht i _ ⟨x,hi,rfl⟩ ((critical_iff (F.smooth t) hi.1).mp hx')⟩

end TwoLink.External.Morse
