module

public import TwoLink.External.GPStep
import TwoLink.External.Glue

/-!
# Separating all points and tangent vectors by finitely many functions

On each patch the scalar functions are a cutoff and its three products
with the ambient sphere coordinates. Wherever the cutoff is identically
one these functions detect all tangent directions.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {Y : Type}

structure Patch (Y : Type) where
  p : Y
  K : Set S
  closed : IsClosed K
  b : S → ℝ
  smooth : Scalar b
  zero : ∀ x ∉ K, b x = 0
  bound : ∀ x, b x ∈ Icc (0:ℝ) 1

namespace Patch

variable (A : Patch Y)

def core : Set S := {x | ∀ᶠ y in 𝓝 x, A.b y = 1}

lemma open_core : IsOpen A.core := isOpen_setOfPred_eventually_nhds

lemma in_core {x} (hx : x ∈ A.core) : A.b x = 1 :=
  (show ∀ᶠ y in 𝓝 x, A.b y = 1 from hx).self_of_nhds

section
variable [TopologicalSpace Y] [ChartedSpace (E 5) Y]

def condition : Set (S × Y) := {z | z.1 ∈ A.K → z.2 ∈ (target A.p).source}

lemma open_condition : IsOpen A.condition := by
  have he : A.condition = (Prod.fst ⁻¹' A.K)ᶜ ∪ Prod.snd ⁻¹' (target A.p).source := by
    ext z
    simp [condition,imp_iff_not_or]
  rw [he]
  exact (A.closed.preimage continuous_fst).isOpen_compl.union
    ((target A.p).open_source.preimage continuous_snd)

end

def test : Option (Fin 3) → S → ℝ
  | none => A.b
  | some i => fun x => A.b x * x.val i

local instance : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

lemma test_smooth (i) : Scalar (A.test i) := by
  cases i with
  | none => exact A.smooth
  | some i =>
    have hv : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun x : S => x.val) := contMDiff_coe_sphere
    exact A.smooth.smul ((EuclideanSpace.proj i : E 3 →L[ℝ] ℝ).contDiff.contMDiff.comp hv)

lemma test_zero (i) : ∀ x ∉ A.K, A.test i x = 0 := by
  intro x hx
  cases i <;> simp [test,A.zero x hx]

lemma test_points {x y : S} (hx : x ∈ A.core) (he : ∀ i, A.test i x = A.test i y) : x = y := by
  have hb := A.in_core hx
  have hc : A.b y = 1 := (he none).symm.trans hb
  apply Subtype.ext
  ext i
  simpa [test,hb,hc] using he (some i)

lemma test_tangent {x : S} (hx : x ∈ A.core) {w : TangentSpace (𝓡 2) x}
    (hw : ∀ i, mvfderiv (𝓡 2) (A.test i) x w = 0) : w = 0 := by
  have hv : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun x : S => x.val) := contMDiff_coe_sphere
  have hi := injective_mvfderiv_subtypeVal_sphere (E := E 3) (n := 2) x
  apply hi
  rw [map_zero]
  ext i
  let π : E 3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : A.test (some i) =ᶠ[𝓝 x] π ∘ (fun y : S => y.val) := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, A.b y = 1 from hx] with y hy
    simp only [test,hy,one_mul]
    rfl
  have hh := hw (some i)
  rw [mv_congr he,mvfderiv_comp_apply x (π.differentiableAt.mdifferentiableAt)
    ((hv x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,π.fderiv] at hh
  exact hh

end Patch

variable [TopologicalSpace Y] [ChartedSpace (E 5) Y] [IsManifold (𝓡 5) ∞ Y]

def Detects (f : C(S,Y)) (a : S → ℝ) : Prop :=
  (∀ x y, f x = f y → a x = a y) ∧ ∀ x, ∀ w : TangentSpace (𝓡 2) x,
    mfderiv (𝓡 2) (𝓡 5) f x w = 0 → mvfderiv (𝓡 2) a x w = 0

omit [IsManifold (𝓡 5) ∞ Y] in
lemma detect_trans {f g : C(S,Y)} {a b : S → ℝ} (h : Refines f g a) (k : Detects f b) :
    Detects g b :=
  ⟨fun x y e => k.1 x y (h.1 x y e).1,fun x w e => k.2 x w (h.2 x w e).1⟩

variable {ι : Type} {Ω : Set (S × Y)} {f : C(S,Y)}

theorem finite_step (ho : IsOpen Ω) (hΩ : Respects Ω f) (hf : Smooth f)
    (A : ι → Patch Y) (i : ι → Option (Fin 3)) (hc : ∀ j, Ω ⊆ (A j).condition)
    (J : Finset ι) :
    ∃ g : C(S,Y), Deforms Ω f g ∧ Smooth g ∧ ∀ j ∈ J, Detects g ((A j).test (i j)) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨f,.refl f hΩ,hf,by simp⟩
  | @insert j J _ ih =>
    obtain ⟨g,hd,hg,hg'⟩ := ih
    have hs : MapsTo g (A j).K (target (A j).p).source :=
      fun x hx => hc j (endpoint hd x) hx
    obtain ⟨g',hd',hs',hr⟩ := step ho (endpoint hd) hg ((A j).test_smooth (i j))
      (A j).closed hs ((A j).test_zero _)
    refine ⟨g',hd.trans hd',hs',fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact ⟨fun x y h => (hr.1 x y h).2,fun x w h => (hr.2 x w h).2⟩
    · exact detect_trans hr (hg' k h)


theorem embedding_of_injective [T2Space Y] (hf : Smooth f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 5) f x)) :
    IsSmoothEmbedding (𝓡 2) (𝓡 5) ∞ f := by
  refine ⟨immersion_of_pointwise fun x => ?_,(f.continuous.isClosedEmbedding hi).isEmbedding⟩
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall hf)
    (IsDiffImmersionAt.of_injective_of_finiteDimensional (hd x)) ?_
  · simp [ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D h
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,h]),by simp⟩

/-- Perturb a smooth map to a smooth embedding subject to the open
constraint on its graph and a finite family of controlled patches. -/
theorem perturb_cover [T2Space Y] [Fintype ι]
    (ho : IsOpen Ω) (hΩ : Respects Ω f) (hf : Smooth f)
    (A : ι → Patch Y) (hc : ∀ j, Ω ⊆ (A j).condition)
    (hcover : ∀ x, ∃ j, x ∈ (A j).core) :
    ∃ g : C(S,Y), Deforms Ω f g ∧ IsSmoothEmbedding (𝓡 2) (𝓡 5) ∞ g := by
  obtain ⟨g,hd,hg,h⟩ := finite_step ho hΩ hf
    (fun p : ι × Option (Fin 3) => A p.1) Prod.snd (fun p => hc p.1) .univ
  have ht (j : ι) (i) : Detects g ((A j).test i) := h (j,i) (Finset.mem_univ _)
  refine ⟨g,hd,embedding_of_injective hg ?_ ?_⟩
  · intro x y he
    obtain ⟨j,hj⟩ := hcover x
    exact (A j).test_points hj (fun i => (ht j i).1 x y he)
  · intro x
    obtain ⟨j,hj⟩ := hcover x
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact (A j).test_tangent hj (fun i => (ht j i).2 x w hw)

end TwoLink.External.GP
