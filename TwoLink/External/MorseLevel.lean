module

public import TwoLink.External.MorseLevelChart
public import TwoLink.External.NormalForm
public import TwoLink.External.Glue

/-!
# The inclusion and universal property of a regular level
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Level

open scoped ContDiff Topology Manifold
open Set Filter Manifold Topology Function

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  [IsManifold (𝓡 (n+1)) ∞ X] {f : X → ℝ} {c : ℝ} (L : Level n f c)

theorem incl_smooth : ContMDiff (𝓡 n) (𝓡 (n+1)) ∞ L.incl := by
  intro x
  let A := L.coordinates x
  have hx : x ∈ A.coord.source := A.center
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ A.coord x :=
    contMDiffOn_chart.contMDiffAt ((chartAt (E n) x).open_source.mem_nhds hx)
  have he : (c,A.coord x) ∈ A.e.target := A.coord.map_source hx
  have hd := A.inverse.contMDiffAt (A.e.open_target.mem_nhds he)
  have h₀ : ContDiffAt ℝ ∞ (fun v : E n => (c,v)) (A.coord x) :=
    contDiffAt_const.prodMk contDiffAt_id
  refine (hd.comp x (h₀.contMDiffAt.comp x hs)).congr_of_eventuallyEq ?_
  filter_upwards [A.coord.open_source.mem_nhds hx] with z hz
  change L.incl z = A.e.symm (c,(A.e (L.incl z)).2)
  rw [← A.slice hz,A.e.left_inv hz]

theorem incl_derivative (x : L.Space) :
    Injective (mfderiv (𝓡 n) (𝓡 (n+1)) L.incl x) := by
  let A := L.coordinates x
  let a := fun y : X => (A.e y).2
  have hd : MDifferentiableAt (𝓡 (n+1)) (𝓡 n) a (L.incl x) :=
    (contDiffAt_snd.contMDiffAt.comp _ (A.direct.contMDiffAt
      (A.e.open_source.mem_nhds A.center))).mdifferentiableAt (by simp)
  have hh : Injective (mfderiv (𝓡 n) (𝓡 n) (a ∘ L.incl) x) :=
    (mdifferentiable_chart (I := 𝓡 n) x).mfderiv_injective (mem_chart_source _ _)
  rw [mfderiv_comp x hd ((L.incl_smooth x).mdifferentiableAt (by simp))] at hh
  exact fun _ _ h => hh (congrArg (mfderiv (𝓡 (n+1)) (𝓡 n) a (L.incl x)) h)

theorem embedding : IsSmoothEmbedding (𝓡 n) (𝓡 (n+1)) ∞ L.incl := by
  refine ⟨immersion_of_pointwise fun x => ?_,L.incl_embedding⟩
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall L.incl_smooth)
    (IsDiffImmersionAt.of_injective_of_finiteDimensional (L.incl_derivative x)) ?_
  · simp [ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro S hs
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,hs]),by simp⟩

theorem lift_smooth {G H M : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {I : ModelWithCorners ℝ G H} [TopologicalSpace M]
    [ChartedSpace H M] {g : M → L.Space} {x : M}
    (h : ContMDiffAt I (𝓡 (n+1)) ∞ (L.incl ∘ g) x) :
    ContMDiffAt I (𝓡 n) ∞ g x := by
  apply (ContMDiffAt.iff_comp_isImmersionAt (L.embedding.isImmersion.isImmersionAt _)).mpr
  exact ⟨L.incl_embedding.isInducing.continuousAt_iff.mpr h.continuousAt,h⟩

end TwoLink.External.Morse.Level
