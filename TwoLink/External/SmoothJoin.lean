module

public import TwoLink.External.JoinAtlas

/-!
# Smooth gluing across a change of coordinates

For an open partial homeomorphism which is smooth with smooth inverse,
the two pieces of the glued space embed by local diffeomorphisms.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.OpenJoin

open Set Filter Topology Manifold
open scoped ContDiff Manifold

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace A X] [ChartedSpace B Y]

theorem compatible_of_gluing (e : OpenPartialHomeomorph X Y)
    (u : OpenPartialHomeomorph X Z) (v : OpenPartialHomeomorph Y Z)
    (hv : v.source = univ)
    (glued : ∀ x y, u x = v y ↔ x ∈ e.source ∧ e x = y)
    (h : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ e e.source) :
    Compatible A B u v := by
  intro x _ hx
  have hs := ((glued x (v.symm (u x))).mp (v.right_inv hx).symm).1
  apply (h.contMDiffAt (e.open_source.mem_nhds hs)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hs] with y hy
  change v.symm (u y) = e y
  rw [(glued y (e y)).mpr ⟨hy,rfl⟩]
  exact v.left_inv (by rw [hv]; exact mem_univ _)

variable [Nonempty X] [Nonempty Y] (e : OpenPartialHomeomorph X Y)

def oldChart : OpenPartialHomeomorph X (Space e) :=
  (left_open e).toOpenPartialHomeomorph (left e)

def newChart : OpenPartialHomeomorph Y (Space e) :=
  (right_open e).toOpenPartialHomeomorph (right e)

theorem chart_cover (z : Space e) : z ∈ (oldChart e).target ∨ z ∈ (newChart e).target := by
  rw [oldChart,newChart,IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact cover e z

variable [IsManifold 𝓘(ℝ,A) ∞ X] [IsManifold 𝓘(ℝ,B) ∞ Y]
  (i : A ≃L[ℝ] F) (j : B ≃L[ℝ] F)

@[instance_reducible] def smoothCharts : ChartedSpace F (Space e) :=
  charts (oldChart e) (newChart e) (chart_cover e) i j

variable (h : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ e e.source)
  (k : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ e.symm e.target)

include h k in
theorem manifold :
    letI := smoothCharts e i j
    IsManifold 𝓘(ℝ,F) ∞ (Space e) :=
  charts_smooth (oldChart e) (newChart e) (chart_cover e) i j
    (compatible_of_gluing e _ _ rfl (fun _ _ => left_eq_right e) h)
    (compatible_of_gluing e.symm _ _ rfl (fun _ _ => right_eq_left e) k)

include h k in
theorem left_local :
    letI := smoothCharts e i j
    IsLocalDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ (left e) := by
  let _ := smoothCharts e i j
  have := manifold e i j h k
  exact fun x => local_of_from i (oldChart e) (fun _ hd => Or.inl hd) ⟨x,mem_univ _⟩

include h k in
theorem right_local :
    letI := smoothCharts e i j
    IsLocalDiffeomorph 𝓘(ℝ,B) 𝓘(ℝ,F) ∞ (right e) := by
  let _ := smoothCharts e i j
  have := manifold e i j h k
  exact fun x => local_of_from j (newChart e) (fun _ hd => Or.inr hd) ⟨x,mem_univ _⟩

end TwoLink.External.OpenJoin
