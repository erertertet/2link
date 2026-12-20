module

public import TwoLink.External.NormalConverse

/-!
# Critical points and normal charts under a local diffeomorphism

Only a germ of equality of the two heights is needed. In particular
critical points away from the surgery site keep their original indices.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open Function Set Filter Topology Manifold
open scoped ContDiff Topology Manifold

section Coordinates

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {H J : Type} [TopologicalSpace H] [TopologicalSpace J]
    {I : ModelWithCorners ℝ A H} {K : ModelWithCorners ℝ B J}
    {X Y : Type} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace J Y] {x : X} {e : X → Y} {f : X → D} {g : Y → D}

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
lemma through (he : IsLocalDiffeomorphAt I K ∞ e x) (eqn : g ∘ e =ᶠ[𝓝 x] f) :
    g =ᶠ[𝓝 (e x)] f ∘ he.localInverse := by
  have ht : Tendsto he.localInverse (𝓝 (e x)) (𝓝 x) := by
    simpa only [he.localInverse_left_inv he.localInverse_mem_target] using
      he.continuousAt_localInverse.tendsto
  filter_upwards [ht.eventually eqn,he.localInverse_eventuallyEq_right] with y hy hy'
  exact (congrArg g hy'.symm).trans hy

lemma through_smooth (he : IsLocalDiffeomorphAt I K ∞ e x)
    (eqn : g ∘ e =ᶠ[𝓝 x] f) (hf : ContMDiffAt I 𝓘(ℝ,D) ∞ f x) :
    ContMDiffAt K 𝓘(ℝ,D) ∞ g (e x) := by
  have hf' : ContMDiffAt I 𝓘(ℝ,D) ∞ f (he.localInverse (e x)) := by
    rw [he.localInverse_left_inv he.localInverse_mem_target]
    exact hf
  exact (hf'.comp (e x) he.contMDiffAt_localInverse).congr_of_eventuallyEq (through he eqn)

end Coordinates

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  [TopologicalSpace Y] [ChartedSpace (E n) Y] {f : X → ℝ} {g : Y → ℝ}
  {x : X} {e : X → Y}

lemma critical_pull
    (he : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e x) (eqn : g ∘ e =ᶠ[𝓝 x] f)
    (hg : Smooth n g) : Critical n g (e x) ↔ Critical n f x := by
  have hd := mvfderiv_comp x ((hg _).mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have h' : mvfderiv (𝓡 n) (g ∘ e) x = mvfderiv (𝓡 n) f x := by
    unfold mvfderiv
    rw [eqn.mfderiv_eq]
    rfl
  rw [h'] at hd
  change mvfderiv (𝓡 n) g (e x) = 0 ↔ mvfderiv (𝓡 n) f x = 0
  rw [hd]
  constructor
  · intro h
    rw [h,ContinuousLinearMap.zero_comp]
  intro h
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (he.mfderivToContinuousLinearEquiv (by simp)).surjective v
  exact DFunLike.congr_fun h u

lemma Normal.push (N : Normal n f x)
    (he : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e x) (eqn : g ∘ e =ᶠ[𝓝 x] f) :
    ∃ M : Normal n g (e x), M.index = N.index ∧ ∀ᶠ z in 𝓝 x, HEq (M.e (e z)) (N.e z) := by
  have hi := he.localInverse_isLocalDiffeomorphAt
  have hz := he.localInverse_left_inv he.localInverse_mem_target
  have hn : IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ,ModelSpace n N.index) ∞
      N.e (he.localInverse (e x)) := by
    rw [hz]
    exact N.e.isLocalDiffeomorphAt _ _ _ N.mem
  have h₀ : (N.e ∘ he.localInverse) (e x) = 0 := by rw [comp_apply,hz,N.zero]
  have he' := through he eqn
  have h : ∀ᶠ y in 𝓝 (e x), g y =
      g (e x) + ‖((N.e ∘ he.localInverse) y).2‖^2 - ‖((N.e ∘ he.localInverse) y).1‖^2 := by
    have hm : he.localInverse (e x) ∈ N.e.source := hz.symm ▸ N.mem
    filter_upwards [he',he.continuousAt_localInverse (N.e.open_source.mem_nhds hm)] with y hy hy'
    rw [hy,he'.self_of_nhds,comp_apply,comp_apply,hz,N.formula _ hy']
    rfl
  obtain ⟨M,hM,hg⟩ := make N.le (hi.comp _ _ hn) h₀ h
  refine ⟨M,hM,?_⟩
  filter_upwards [he.contMDiffAt.continuousAt.eventually hg,
    he.localInverse_eventuallyEq_left] with z hz' hv
  exact hz'.trans (heq_of_eq (congrArg N.e hv))

end TwoLink.External.Morse
