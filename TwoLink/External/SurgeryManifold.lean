module

public import TwoLink.External.SurgeryChart
public import TwoLink.External.OpenImmersion

/-!
# The smooth surgery manifold

The only dimensional condition is p+q+1=n. In dimension five this
handles sphere surgery and circle surgery in the same construction.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] {p q n : ℕ}

abbrev PatchModel (p q : ℕ) := E p × E (q+1)

local instance patchAtlas : ChartedSpace (PatchModel p q) (Patch p q) :=
  inferInstanceAs (ChartedSpace (ModelProd (E p) (E (q+1))) (Patch p q))

local instance patchManifold : IsManifold 𝓘(ℝ,PatchModel p q) ∞ (Patch p q) := by
  rw [modelWithCornersSelf_prod]
  have : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨finrank_euclideanSpace_fin⟩
  exact inferInstanceAs (IsManifold (Model p q) ∞ (Sphere p × E (q+1)))

theorem rank (h : p + q + 1 = n) :
    Module.finrank ℝ (PatchModel p q) = Module.finrank ℝ (E n) := by
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin,← Nat.add_assoc,h]

variable [ChartedSpace (E n) X]

/-- Form a tube from any equal-dimensional smooth product embedding. -/
def neighborhood (h : p + q + 1 = n) {f : Patch p q → X}
    (hf : IsSmoothEmbedding (Model p q) (𝓡 n) ∞ f) : Tube X p q where
  map := f
  emb := by
    unfold Model at hf
    rw [← modelWithCornersSelf_prod] at hf
    exact OpenImmersion.isOpen hf (rank h)

namespace Tube

variable [T2Space X] (T : Tube X p q)

def Smooth (n : ℕ) [ChartedSpace (E n) X] : Prop :=
  IsSmoothEmbedding (Model p q) (𝓡 n) ∞ T.map

variable (hf : T.Smooth n)

include hf in
theorem exchange_smooth :
    ContMDiffOn (𝓡 n) 𝓘(ℝ,PatchModel q p) ∞ T.exchange T.exchange.source := by
  intro x hx
  unfold Smooth Model at hf
  rw [← modelWithCornersSelf_prod] at hf
  have ha : ContMDiffAt (𝓡 n) 𝓘(ℝ,PatchModel p q) ∞ T.coord.symm x.val :=
    OpenImmersion.inverse hf T.emb (T.source.mp hx)
  have hb := flip_smooth (x := T.coord.symm x.val) hx.2.2
  unfold Model at hb
  rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod] at hb
  exact (hb.comp x (ha.comp x (contMDiff_subtypeVal x))).contMDiffWithinAt

include hf in
theorem exchange_inverse_smooth :
    ContMDiffOn 𝓘(ℝ,PatchModel q p) (𝓡 n) ∞ T.exchange.symm T.exchange.target := by
  intro z hz
  have hb := flip_smooth (T.target.mp hz)
  unfold Smooth Model at hf
  unfold Model at hb
  rw [← modelWithCornersSelf_prod] at hf
  rw [← modelWithCornersSelf_prod,← modelWithCornersSelf_prod] at hb
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff T.old _ _).mp
  apply ((hf.contMDiff _).comp z hb).congr_of_eventuallyEq
  filter_upwards [T.exchange.open_target.mem_nhds hz] with x hx
  exact T.exchange_symm_eq (T.target.mp hx)

variable [IsManifold (𝓡 n) ∞ X] (dim : p + q + 1 = n)

def changeModel (h : p + q + 1 = n) : PatchModel q p ≃L[ℝ] E n :=
  ContinuousLinearEquiv.ofFinrankEq (rank (by rwa [Nat.add_comm q p]))

@[instance_reducible] def atlas (h : p + q + 1 = n) : ChartedSpace (E n) T.Result :=
  OpenJoin.smoothCharts T.exchange (ContinuousLinearEquiv.refl ℝ _) (changeModel h)

include hf in
theorem manifold :
    letI := T.atlas dim
    IsManifold (𝓡 n) ∞ T.Result :=
  OpenJoin.manifold T.exchange _ _ (T.exchange_smooth hf) (T.exchange_inverse_smooth hf)

include hf in
theorem keep_local :
    letI := T.atlas dim
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ T.keep :=
  OpenJoin.left_local T.exchange (ContinuousLinearEquiv.refl ℝ _) (changeModel dim)
    (T.exchange_smooth hf) (T.exchange_inverse_smooth hf)

include hf in
theorem insert_local :
    letI := T.atlas dim
    IsLocalDiffeomorph (Model q p) (𝓡 n) ∞ T.insert := by
  unfold Model
  rw [← modelWithCornersSelf_prod]
  exact OpenJoin.right_local T.exchange (ContinuousLinearEquiv.refl ℝ _) (changeModel dim)
    (T.exchange_smooth hf) (T.exchange_inverse_smooth hf)

end Tube
end TwoLink.External.SurgerySpace
