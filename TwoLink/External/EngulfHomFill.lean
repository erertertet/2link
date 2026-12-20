module

public import TwoLink.External.EngulfSweepBox
public import TwoLink.External.HigherHurDisk
public import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Filling the boundary of a prism in a two-connected target

Identify the prism with a closed ball by the gauge-rescaling homeomorphism.
Simple connectivity fills circles. Vanishing second homology and the proved
Hurewicz theorem fill two-spheres.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Metric Function Filter HigherHur
open scoped ContDiff Manifold

def prism (p : ℕ) : Set (E p × ℝ) := box p ×ˢ Icc 0 1

variable {p : ℕ}

lemma prism_compact (p : ℕ) : IsCompact (prism p) := (box_compact _).prod isCompact_Icc

lemma prism_convex (p : ℕ) : Convex ℝ (prism p) := by
  apply Convex.prod _ (convex_Icc _ _)
  have he : box p = ⋂ i : Fin p,
      (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Icc (-1:ℝ) 1 := by
    ext x
    rw [mem_iInter]
    exact forall_congr' fun i => abs_le
  rw [he]
  exact convex_iInter fun i =>
    (convex_Icc _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

lemma prism_interior (p : ℕ) : (interior (prism p)).Nonempty := by
  rw [prism,interior_prod_eq,interior_Icc]
  exact ⟨(0,1/2),box_inside.mpr (fun i => by simp),by norm_num,by norm_num⟩

lemma prism_homeomorph (p : ℕ) :
    ∃ e : (E p × ℝ) ≃ₜ E (p+1), e '' prism p = closedBall 0 1 ∧
      e '' frontier (prism p) = sphere 0 1 := by
  let a : (E p × ℝ) ≃L[ℝ] E (p+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have hc : Convex ℝ (a '' prism p) := (prism_convex _).linear_image a.toLinearMap
  have hi : (interior (a '' prism p)).Nonempty := by
    change (interior (a.toHomeomorph '' prism p)).Nonempty
    rw [← a.toHomeomorph.image_interior]
    exact (prism_interior p).image _
  have hk := (prism_compact p).image a.continuous
  obtain ⟨b,_,h₁,h₂⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi
    hk.isBounded
  rw [hk.isClosed.closure_eq] at h₁
  change b '' frontier (a.toHomeomorph '' prism p) = _ at h₂
  rw [← a.toHomeomorph.image_frontier] at h₂
  rw [image_image] at h₁ h₂
  exact ⟨a.toHomeomorph.trans b,h₁,h₂⟩

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [Subsingleton (Ambient.H₂ X)]

lemma sphere_fill (hp : p = 1 ∨ p = 2) (f : C(Sphere p,X)) :
    ∃ g : C(Ball (p+1),X), ∀ v : Sphere p, g (rim v) = f v := by
  rcases hp with rfl|rfl
  · obtain ⟨a⟩ := ((NormedSpace.sphere_nonempty (x := (0:E 2)) (r := 1)).mpr zero_le_one).coe_sort
    exact HigherHur.extend f (descend a f (Based.edge_caps _).relative).homotopic
  exact HigherHur.extend f (null_two f (Classical.arbitrary X))

lemma prism_fill (hp : p = 1 ∨ p = 2) (f : E p × ℝ → X)
    (hf : ContinuousOn f (frontier (prism p))) :
    ∃ g : E p × ℝ → X, ContinuousOn g (prism p) ∧ EqOn g f (frontier (prism p)) := by
  classical
  obtain ⟨e,he,hb⟩ := prism_homeomorph p
  have hmem (v : Sphere p) : e.symm v.val ∈ frontier (prism p) := by
    obtain ⟨z,hz,h⟩ := (show v.val ∈ e '' frontier (prism p) by rw [hb]; exact v.property)
    rwa [← h,e.symm_apply_apply]
  let F : C(Sphere p,X) :=
    ⟨fun v => f (e.symm v.val),hf.comp_continuous
      (e.symm.continuous.comp continuous_subtypeVal) hmem⟩
  obtain ⟨G,hG⟩ := sphere_fill hp F
  have hs (x : prism p) : e x.val ∈ closedBall 0 1 := by
    rw [← he]
    exact mem_image_of_mem _ x.property
  let r (x : prism p) : Ball (p+1) := ⟨e x.val,hs x⟩
  let g (x : E p × ℝ) := if h : x ∈ prism p then G (r ⟨x,h⟩) else f x
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · have hg : (prism p).domRestrict g = G ∘ r := funext fun x => by simp [g,x.property]
    rw [hg]
    exact G.continuous.comp ((e.continuous.comp continuous_subtypeVal).subtype_mk hs)
  · intro x hx
    have hm := frontier_subset_iff_isClosed.mpr (prism_compact p).isClosed hx
    let v : Sphere p := ⟨e x,by rw [← hb]; exact mem_image_of_mem _ hx⟩
    simp only [g,dite_eq_left hm]
    exact (hG v).trans (congrArg f (e.symm_apply_apply x))

end TwoLink.External.Engulf.Sweep
