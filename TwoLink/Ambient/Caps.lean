module

public import TwoLink.Ambient.AHSS
public import TwoLink.Ambient.Necessity

/-!
# Removing the independent mixed classes in degree four

A cap is an actual extension across the closed three-ball. The linear
parity equations for the attaching disks are solved over ℤ/2. The
relative spectral sequence is used to prove detection by the base and
individual circle coordinates.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Link X m}

/-- The boundary of the closed disk with its input parametrization. -/
def sphereInBall : C(Sphere 2,D₃) where
  toFun x := ⟨x.val,Metric.sphere_subset_closedBall x.property⟩
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtypeVal

structure Link.Cap (L : Link X m) (i : Fin m) where
  fill : C(D₃,X)
  boundary : fill.comp sphereInBall = L.component i

namespace Bordism

variable {P : Type} [Group P] {ν : Fin m → P}

/-- The bouquet splitting and the exact sequence of the pair. The two
tests on BP restrict to the splitting on the bouquet. -/
structure Splitting (ν : Fin m → P) where
  bouquet : Type
  absolute : Type
  relative : Type
  base : Type
  circle : Type
  [add₁ : AddCommGroup bouquet]
  [add₂ : AddCommGroup absolute]
  [add₃ : AddCommGroup relative]
  [add₄ : AddCommGroup base]
  [add₅ : AddCommGroup circle]
  page : Relative ν relative
  into : bouquet →+ absolute
  out : absolute →+ relative
  exact : ∀ z, out z = 0 → ∃ y, into y = z
  forget : absolute →+ base
  reduced : Fin m → absolute →+ circle
  wedge : bouquet ≃+ base × (Fin m → circle)
  first : ∀ y, (wedge y).1 = forget (into y)
  second : ∀ y i, (wedge y).2 i = reduced i (into y)

attribute [instance] Splitting.add₁ Splitting.add₂ Splitting.add₃ Splitting.add₄ Splitting.add₅

namespace Splitting

variable (S : Splitting ν)

theorem onto (hb : AbelianBasis ν) (t : TargetGroup P) : Function.Surjective S.into := by
  intro z
  exact S.exact z ((S.page.vanish hb t).elim _ _)

/-- The coordinate classes detect all absolute classes, including the
mixed terms with the ambient manifold. -/
theorem detect (hb : AbelianBasis ν) (t : TargetGroup P) (z : S.absolute)
    (hz : S.forget z = 0) (hc : ∀ i, S.reduced i z = 0) : z = 0 := by
  obtain ⟨y,rfl⟩ := S.onto hb t z
  have he : S.wedge y = 0 := by
    apply Prod.ext
    · exact (S.first y).trans hz
    · exact funext fun i => (S.second y i).trans (hc i)
  have h := S.wedge.injective (he.trans (map_zero _).symm)
  rw [h,map_zero]

end Splitting

theorem odd_class {A : Type} [AddCommGroup A] {w : A →+ ZMod 2}
    (h : w ≠ 0) : ∃ a, w a = 1 := by
  by_contra he
  apply h
  apply AddMonoidHom.ext
  intro a
  have d : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  exact (d (w a)).resolve_right (fun e => he ⟨a,e⟩)

/-- On a spin background take the spin presentation. Otherwise a single
odd class suffices to reverse the obstruction on any chosen sublink. -/
theorem correct_parities {A ι : Type} [AddCommGroup A] (w : A →+ ZMod 2)
    (b : ι → ZMod 2) (spin : w = 0 → ∀ i, b i = 0) :
    ∃ a : ι → A, ∀ i, b i + w (a i) = 0 := by
  by_cases h : w = 0
  · exact ⟨fun _ => 0,fun i => by rw [spin h i,map_zero,add_zero]⟩
  obtain ⟨v,hv⟩ := odd_class h
  refine ⟨fun i => if b i = 0 then 0 else v,fun i => ?_⟩
  have d : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases d (b i) with hi|hi
  · simp [hi]
  · simp only [hi,one_ne_zero,ite_false,hv]
    decide

/-- Data from one relative spin surgery presentation. The disk choices
are indexed by integral two-classes in X. The last implication is the
bordism relation of the trace when the twisted spin structure extends. -/
structure FiberPresentation (L : Link X m) (i : Fin m) (w : H₂ X →+ ZMod 2)
    {C : Type} [AddCommGroup C] (fiber : L.Cap i → C) where
  handles : ℕ
  initial : Fin handles → ZMod 2
  spin : w = 0 → ∀ j, initial j = 0
  finalBall : (Fin handles → H₂ X) → L.Cap i
  trace : ∀ a, (∀ j, initial j + w (a j) = 0) → fiber (finalBall a) = 0

/-- The base class is killed by the original trace. Each regular fiber
uses only the cap on its own handle. -/
structure Trace (L : Link X m) (S : Splitting ν) where
  w₂ : H₂ X →+ ZMod 2
  difference : (∀ i, L.Cap i) → S.absolute
  unmarked : ∀ a, S.forget (difference a) = 0
  fiber : ∀ i, L.Cap i → S.circle
  regular : ∀ a i, S.reduced i (difference a) = fiber i (a i)
  presentation : ∀ i, FiberPresentation L i w₂ (fiber i)

theorem Trace.cancel {S : Splitting ν} (T : Trace L S)
    (hb : AbelianBasis ν) (t : TargetGroup P) : ∃ a, T.difference a = 0 := by
  have each (i : Fin m) : ∃ c, T.fiber i c = 0 := by
    let d := T.presentation i
    obtain ⟨a,ha⟩ := correct_parities T.w₂ d.initial d.spin
    exact ⟨d.finalBall a,d.trace a ha⟩
  choose a ha using each
  exact ⟨a,S.detect hb t _ (T.unmarked a) (fun i => (T.regular a i).trans (ha i))⟩

end Bordism
end TwoLink.Ambient
