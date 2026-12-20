module

public import TwoLink.External.RegularNormalize
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphism along the zero section

A map from a regular level times its normal space which fixes the
zero section and projects to the normal parameter under the defining
function has invertible derivative along that section.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma injective_derivative {f : D × B → A} {x : D} {d : A → D} {g : A → B}
    (hf : DifferentiableAt ℝ f (x,0)) (hd : DifferentiableAt ℝ d (f (x,0)))
    (hg : DifferentiableAt ℝ g (f (x,0)))
    (h₁ : ∀ᶠ y in 𝓝 x, d (f (y,0)) = y) (h₂ : ∀ᶠ z in 𝓝 (x,(0 : B)), g (f z) = z.2) :
    Injective (fderiv ℝ f (x,0)) := by
  have hL := ((hd.hasFDerivAt.comp _ hf.hasFDerivAt).comp x
    (hasFDerivAt_prodMk_left x 0)).unique ((hasFDerivAt_id x).congr_of_eventuallyEq (f₁ := (d ∘ f) ∘ fun u => (u,0)) h₁)
  have hR := (hg.hasFDerivAt.comp _ hf.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq h₂)
  rw [injective_iff_map_eq_zero]
  rintro ⟨u,v⟩ h
  have hv := DFunLike.congr_fun hR (u,v)
  rw [ContinuousLinearMap.comp_apply,h,map_zero] at hv
  obtain rfl : v = 0 := hv.symm
  have hu := DFunLike.congr_fun hL u
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply,h,map_zero] at hu
  exact Prod.ext hu.symm rfl

abbrev prodModel (D B : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := 𝓘(ℝ,D).prod 𝓘(ℝ,B)

variable {P : RegularLevel A B D} {K : Set A}

namespace Lift

variable (F : P.Lift K) {x : P.Space}

def tube (p : P.Space × B) := F.map (p.1.val,p.2)

lemma center_tube (hx : x.val ∈ K) : F.tube (x,0) = x.val :=
  (F.center x.val hx).self_of_nhds

lemma proj_tube (hx : x.val ∈ K) :
    ∀ᶠ p in 𝓝 (x,(0 : B)), P.g (F.tube p) = p.2 := by
  have ht : Tendsto (fun p : P.Space × B => (p.1.val,p.2)) (𝓝 (x,0)) (𝓝 (x.val,0)) :=
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).continuousAt
  filter_upwards [ht.eventually (F.change _ hx)] with p hp
  exact hp.trans (by rw [p.1.property.2,add_zero])

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]

def expression (x : P.Space) (p : D × B) : A :=
  F.tube ((chartAt D x).symm p.1,p.2)

lemma expression_smooth (hx : x.val ∈ K) :
    ∀ᶠ p in 𝓝 (chartAt D x x,(0 : B)), ContDiffAt ℝ ∞ (F.expression x) p := by
  let c := P.coordinates x
  have hm : x ∈ c.chart.source := c.center
  have ht : c.chart x ∈ c.chart.target := c.chart.map_source hm
  let a (z : D × B) := (c.e.symm (0,z.1),z.2)
  have ho : IsOpen {p : D × B | p.1 ∈ c.chart.target} :=
    c.chart.open_target.preimage continuous_fst
  have hs (z : D × B) (hz : z.1 ∈ c.chart.target) : ContDiffAt ℝ ∞ a z :=
    ((c.inverse.contDiffAt (c.e.open_target.mem_nhds hz)).comp z
      (contDiffAt_const.prodMk contDiffAt_fst)).prodMk contDiffAt_snd
  have ha : a (c.chart x,0) = (x.val,0) := by
    change (c.e.symm (0,(c.e x.val).2),(0 : B)) = _
    rw [← c.slice x,c.e.left_inv c.center]
  have hv : Tendsto a (𝓝 (c.chart x,0)) (𝓝 (x.val,0)) := by
    rw [← ha]
    exact (hs _ ht).continuousAt
  filter_upwards [hv.eventually (F.smooth _ hx),
    ho.mem_nhds (show (c.chart x,(0 : B)).1 ∈ c.chart.target from ht)] with z hz hm'
  refine (hz.comp z (hs z hm')).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hm'] with y hy
  change F.map ((c.lift y.1).val,y.2) = F.map (c.e.symm (0,y.1),y.2)
  rw [c.lift_val hy]

variable [FiniteDimensional ℝ B]

lemma expression_invertible (hx : x.val ∈ K) :
    (fderiv ℝ (F.expression x) (chartAt D x x,0)).IsInvertible := by
  let c := P.coordinates x
  let d (y : A) := (c.e y).2
  have hm : x ∈ c.chart.source := c.center
  have ht : c.chart x ∈ c.chart.target := c.chart.map_source hm
  have he : F.expression x (c.chart x,0) = x.val := by
    change F.tube (c.chart.symm (c.chart x),0) = _
    rw [c.chart.left_inv hm,F.center_tube hx]
  have hd : DifferentiableAt ℝ d (F.expression x (c.chart x,0)) := by
    rw [he]
    exact (c.direct.contDiffAt (c.e.open_source.mem_nhds c.center)).snd.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ P.g (F.expression x (c.chart x,0)) := by
    rw [he]
    exact (P.smooth_at x.property).differentiableAt (by simp)
  have hv : Tendsto c.chart.symm (𝓝 (c.chart x)) (𝓝 x) := by
    have h := (c.chart.symm.continuousAt ht).tendsto
    rwa [c.chart.left_inv hm] at h
  have h₁ : ∀ᶠ z in 𝓝 (c.chart x), d (F.expression x (z,0)) = z := by
    have hp := P.incl_embedding.continuous.continuousAt.tendsto.comp hv
    filter_upwards [c.chart.open_target.mem_nhds ht,hp.eventually (F.center _ hx)] with z hz hc
    change d (F.map ((c.chart.symm z).val,0)) = z
    rw [show F.map ((c.chart.symm z).val,0) = (c.chart.symm z).val from hc]
    exact c.chart.right_inv hz
  have h₂ : ∀ᶠ z in 𝓝 (c.chart x,(0 : B)), P.g (F.expression x z) = z.2 := by
    have h₁ : Tendsto (Prod.fst : D × B → D) (𝓝 (c.chart x,0)) (𝓝 (c.chart x)) :=
      continuous_fst.continuousAt
    have h₂ : Tendsto (Prod.snd : D × B → B) (𝓝 (c.chart x,0)) (𝓝 0) :=
      continuous_snd.continuousAt
    have ha : Tendsto (fun p : D × B => (c.chart.symm p.1,p.2))
        (𝓝 (c.chart x,0)) (𝓝 (x,0)) :=
      (hv.comp h₁).prodMk_nhds h₂
    exact ha.eventually (F.proj_tube hx)
  have hi := injective_derivative
    ((F.expression_smooth hx).self_of_nhds.differentiableAt (by simp)) hd hg h₁ h₂
  have hdim : Module.finrank ℝ (D × B) = Module.finrank ℝ A := by
    rw [Module.finrank_prod,Nat.add_comm,P.dim]
  exact Sard.invertible_of_surjective hdim
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (F.expression x) (chartAt D x x,0)).toLinearMap) hdim).mp hi)

theorem local_tube (hx : x.val ∈ K) :
    IsLocalDiffeomorphAt (prodModel D B) 𝓘(ℝ,A) ∞ F.tube (x,0) := by
  let c := chartAt D x
  let a := c.prod (OpenPartialHomeomorph.refl B)
  have h₁ : ContMDiffOn (prodModel D B) 𝓘(ℝ,D × B) ∞ a a.source := by
    intro z hz
    have hd : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c z.1 :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hz.1)
    exact ((hd.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd).contMDiffWithinAt
  have h₂ : ContMDiffOn 𝓘(ℝ,D × B) (prodModel D B) ∞ a.symm a.target := by
    intro z hz
    have hd : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm z.1 :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.1)
    exact ((hd.comp z contDiffAt_fst.contMDiffAt).prodMk
      contDiffAt_snd.contMDiffAt).contMDiffWithinAt
  let d : PartialDiffeomorph (prodModel D B) 𝓘(ℝ,D × B) (P.Space × B) (D × B) ∞ :=
    ⟨a.toPartialEquiv,a.open_source,a.open_target,h₁,h₂⟩
  obtain ⟨V,hV,hv,hx'⟩ := _root_.mem_nhds_iff.mp (F.expression_smooth hx)
  have hs : ContDiffOn ℝ ∞ (F.expression x) V := fun _ hz => (hV hz).contDiffWithinAt
  obtain ⟨e,he,hm,hu,hi⟩ := Sard.inverse_chart hv hs hx' (F.expression_invertible hx)
  have hf : ContDiffOn ℝ ∞ e e.source := by rw [he]; exact hs.mono hu
  let b : PartialDiffeomorph 𝓘(ℝ,D × B) 𝓘(ℝ,A) (D × B) A ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,
      contMDiffOn_iff_contDiffOn.mpr hf,contMDiffOn_iff_contDiffOn.mpr hi⟩
  unfold IsLocalDiffeomorphAt
  refine ⟨d.trans b,⟨⟨mem_chart_source _ _,mem_univ _⟩,hm⟩,?_⟩
  intro z hz
  change F.tube z = e (c z.1,z.2)
  rw [he]
  change F.tube z = F.tube (c.symm (c z.1),z.2)
  rw [c.left_inv hz.1.1]

lemma eventually_local (hx : x.val ∈ K) :
    ∀ᶠ p in 𝓝 (x,(0 : B)), IsLocalDiffeomorphAt (prodModel D B) 𝓘(ℝ,A) ∞ F.tube p := by
  obtain ⟨φ,hp,he⟩ := F.local_tube hx
  filter_upwards [φ.open_source.mem_nhds hp] with p hp'
  exact ⟨φ,hp',he⟩

lemma locally_injective (hx : x.val ∈ K) :
    ∃ V ∈ 𝓝 (x,(0 : B)), InjOn F.tube V := by
  obtain ⟨φ,hp,he⟩ := F.local_tube hx
  refine ⟨φ.source,φ.open_source.mem_nhds hp,fun _ hz _ hw h => ?_⟩
  exact φ.toPartialEquiv.injOn hz hw ((he hz).symm.trans (h.trans (he hw)))

end Lift

end TwoLink.External.RegularLevel
