module

public import TwoLink.External.OpenJoin
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transporting smooth charts across open inclusions

The two sides of a surgery can have different normed model spaces.
Charts on each piece take values in a common normed space F, via
the chosen continuous linear identifications.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.OpenJoin

open Set Filter Topology Manifold IsManifold
open scoped ContDiff Manifold

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace A X] [ChartedSpace B Y]

/-- A chart with both directions smooth in the original atlas. -/
structure Coord (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    {X F : Type} [TopologicalSpace X] [ChartedSpace A X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : OpenPartialHomeomorph X F) : Prop where
  direct : ∀ x ∈ c.source, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ c x
  inverse : ∀ y ∈ c.target, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,A) ∞ c.symm y

theorem coord_at [IsManifold 𝓘(ℝ,A) ∞ X] (i : A ≃L[ℝ] F) (x : X) :
    ∃ c : OpenPartialHomeomorph X F, Coord A c ∧ x ∈ c.source := by
  let c := chartAt A x
  have hc : c ∈ maximalAtlas 𝓘(ℝ,A) ∞ X := chart_mem_maximalAtlas x
  refine ⟨c.trans i.toHomeomorph.toOpenPartialHomeomorph,⟨?_,?_⟩,
    mem_chart_source _ _,mem_univ _⟩
  · intro y hy
    have hi : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ i (c y) :=
      contMDiffAt_iff_contDiffAt.mpr i.contDiff.contDiffAt
    exact hi.comp y (contMDiffAt_of_mem_maximalAtlas hc hy.1)
  · intro y hy
    have hi : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,A) ∞ i.symm y :=
      contMDiffAt_iff_contDiffAt.mpr i.symm.contDiff.contDiffAt
    exact (contMDiffAt_symm_of_mem_maximalAtlas hc (x := i.symm y) hy.2).comp y hi

def From (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A X]
    (u : OpenPartialHomeomorph X Z) (d : OpenPartialHomeomorph Z F) : Prop :=
  ∃ c : OpenPartialHomeomorph X F, Coord A c ∧ d = u.symm.trans c

def Compatible (A B : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace A X] [ChartedSpace B Y]
    (u : OpenPartialHomeomorph X Z) (v : OpenPartialHomeomorph Y Z) : Prop :=
  ∀ x ∈ u.source, u x ∈ v.target → ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ (v.symm ∘ u) x

theorem compatible_refl (u : OpenPartialHomeomorph X Z) : Compatible A A u u := by
  intro x hx _
  apply (contMDiffAt_id (I := 𝓘(ℝ,A)) (n := ∞) (x := x)).congr_of_eventuallyEq
  filter_upwards [u.open_source.mem_nhds hx] with y hy
  exact u.left_inv hy

theorem compatible_transition {u : OpenPartialHomeomorph X Z} {v : OpenPartialHomeomorph Y Z}
    (h : Compatible A B u v) {c d : OpenPartialHomeomorph Z F}
    (hc : From A u c) (hd : From B v d) :
    ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source := by
  obtain ⟨c,hc,rfl⟩ := hc
  obtain ⟨d,hd,rfl⟩ := hd
  intro y hy
  have h₁ := hc.inverse y hy.1.1
  have h₂ := h _ hy.1.2 hy.2.1
  have h₃ := hd.direct _ hy.2.2
  exact (contMDiffAt_iff_contDiffAt.mp
    (h₃.comp y (h₂.comp y h₁))).contDiffWithinAt

section Charts

variable [IsManifold 𝓘(ℝ,A) ∞ X] [IsManifold 𝓘(ℝ,B) ∞ Y]
  (u : OpenPartialHomeomorph X Z) (v : OpenPartialHomeomorph Y Z)
  (hv : ∀ z, z ∈ u.target ∨ z ∈ v.target)
  (i : A ≃L[ℝ] F) (j : B ≃L[ℝ] F)

include hv i j in
theorem exists_chart (z : Z) :
    ∃ d : OpenPartialHomeomorph Z F, z ∈ d.source ∧ (From A u d ∨ From B v d) := by
  rcases hv z with hu | hu
  · obtain ⟨c,hc,hx⟩ := coord_at i (u.symm z)
    exact ⟨u.symm.trans c,⟨hu,hx⟩,.inl ⟨c,hc,rfl⟩⟩
  · obtain ⟨c,hc,hx⟩ := coord_at j (v.symm z)
    exact ⟨v.symm.trans c,⟨hu,hx⟩,.inr ⟨c,hc,rfl⟩⟩

/-- Atlas induced by two covering open charts with values in smooth manifolds. -/
@[instance_reducible] def charts : ChartedSpace F Z where
  atlas := {d | From A u d ∨ From B v d}
  chartAt z := (exists_chart u v hv i j z).choose
  mem_chart_source z := (exists_chart u v hv i j z).choose_spec.1
  chart_mem_atlas z := (exists_chart u v hv i j z).choose_spec.2

theorem charts_smooth (huv : Compatible A B u v) (hvu : Compatible B A v u) :
    letI := charts u v hv i j
    IsManifold 𝓘(ℝ,F) ∞ Z := by
  let _ := charts u v hv i j
  apply isManifold_of_contDiffOn
  intro c d hc hd
  change From A u c ∨ From B v c at hc
  change From A u d ∨ From B v d at hd
  have h : ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source := by
    rcases hc with hc|hc <;> rcases hd with hd|hd
    · exact compatible_transition (compatible_refl u) hc hd
    · exact compatible_transition huv hc hd
    · exact compatible_transition hvu hc hd
    · exact compatible_transition (compatible_refl v) hc hd
  exact h.mono (fun _ hy => hy.1)

end Charts

/-- A covered piece is a local diffeomorphism into the common atlas. -/
theorem local_of_from [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
    [IsManifold 𝓘(ℝ,A) ∞ X] (i : A ≃L[ℝ] F) (u : OpenPartialHomeomorph X Z)
    (h : ∀ d : OpenPartialHomeomorph Z F, From A u d → d ∈ atlas F Z) :
    IsLocalDiffeomorphOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ u u.source := by
  have key (x : X) (hx : x ∈ u.source) :
      ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ u x ∧ ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,A) ∞ u.symm (u x) := by
    obtain ⟨c,hc,hy⟩ := coord_at i x
    let d := u.symm.trans c
    have hd : d ∈ maximalAtlas 𝓘(ℝ,F) ∞ Z := subset_maximalAtlas (h _ ⟨c,hc,rfl⟩)
    have hm : u x ∈ d.source := ⟨u.map_source hx,by
      change u.symm (u x) ∈ c.source
      rwa [u.left_inv hx]⟩
    have ht : c x ∈ d.target := ⟨c.map_source hy,by
      change c.symm (c x) ∈ u.source
      rwa [c.left_inv hy]⟩
    constructor
    · apply ((contMDiffAt_symm_of_mem_maximalAtlas hd ht).comp x
        (hc.direct x hy)).congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds hy] with y h
      exact congrArg u (c.left_inv h).symm
    · have h' : d (u x) ∈ c.target := c.map_source hm.2
      apply ((hc.inverse _ h').comp (u x)
        (contMDiffAt_of_mem_maximalAtlas hd hm)).congr_of_eventuallyEq
      filter_upwards [d.open_source.mem_nhds hm] with y h
      exact (c.left_inv h.2).symm
  have inv : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,A) ∞ u.symm u.target := by
    intro y hy
    have hy' := (key _ (u.map_target hy)).2
    rw [u.right_inv hy] at hy'
    exact hy'.contMDiffWithinAt
  let p : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,F) X Z ∞ :=
    ⟨u.toPartialEquiv,u.open_source,u.open_target,
      fun x hx => (key x hx).1.contMDiffWithinAt,inv⟩
  exact fun x => PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ p x.property

end TwoLink.External.OpenJoin
