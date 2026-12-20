module

public import TwoLink.External.MorseHandleSplit

/-!
# Birth and death at an extreme Morse index
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a d : ℝ} {S : Set X} {x : X}

namespace Crossing

variable {A : Level n f (a-d)} {B : Level n f (a+d)} {k l : ℕ}
  (C : Crossing k l A B S)

lemma up {y : X} (hy : y ∈ S) (he : f y = a-d) :
    Routed (n+1) f S 1 C.product.go C.product.back (y,2*d) := by
  have := C.lower.pos
  exact C.product.forward _ ⟨hy,by rw [mem_preimage,he]; constructor <;> linarith⟩ _
    (by constructor <;> linarith)

lemma down {y : X} (hy : y ∈ S) (he : f y = a+d) :
    Routed (n+1) f S (-1) C.product.back C.product.go (y,2*d) := by
  have := C.lower.pos
  exact C.product.reverse _ ⟨hy,by rw [mem_preimage,he]; constructor <;> linarith⟩ _
    (by constructor <;> linarith)

lemma up_height {y : X} (hy : y ∈ S) (he : f y = a-d) : f (C.product.go (y,2*d)) = a+d := by
  rw [(C.up hy he).1.height]
  simp only [he]
  ring

lemma down_height {y : X} (hy : y ∈ S) (he : f y = a+d) : f (C.product.back (y,2*d)) = a-d := by
  rw [(C.down hy he).1.height]
  simp only [he]
  ring

def birth (C : Crossing 0 (n+1) A B S) : Split A B S d where
  empty := C.lower
  sphere := C.upper
  go y := C.product.go (y,2*d)
  back y := C.product.back (y,2*d)
  level _ hy he := C.up_height hy he
  back_level _ hy he := C.down_height hy he
  side _ hy he := (C.up hy he).mem hy
  back_side _ hy he := (C.down hy he).mem hy
  smooth y hy he := (C.up hy he).1.smooth.comp y
    (f := fun z => (z,2*d)) (contMDiffAt_id.prodMk contMDiffAt_const)
  back_smooth y hy he := (C.down hy he).1.smooth.comp y
    (f := fun z => (z,2*d)) (contMDiffAt_id.prodMk contMDiffAt_const)
  left _ hy he := (C.up hy he).1.cancel
  right _ hy he := (C.down hy he).1.cancel

def death (C : Crossing (n+1) 0 A B S) : Split B A S d where
  empty := C.upper
  sphere := C.lower
  go y := C.product.back (y,2*d)
  back y := C.product.go (y,2*d)
  level _ hy he := C.down_height hy he
  back_level _ hy he := C.up_height hy he
  side _ hy he := (C.down hy he).mem hy
  back_side _ hy he := (C.up hy he).mem hy
  smooth y hy he := (C.down hy he).1.smooth.comp y
    (f := fun z => (z,2*d)) (contMDiffAt_id.prodMk contMDiffAt_const)
  back_smooth y hy he := (C.up hy he).1.smooth.comp y
    (f := fun z => (z,2*d)) (contMDiffAt_id.prodMk contMDiffAt_const)
  left _ hy he := (C.down hy he).1.cancel
  right _ hy he := (C.up hy he).1.cancel

end Crossing

namespace Normal

variable [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X] [SecondCountableTopology X]
  (N : Normal (n+1) f x)

theorem birth (h : N.index = 0)
    (hf : Smooth (n+1) f) {r : ℝ} (hr : 0 < r)
    (hc : IsCompact (f ⁻¹' Icc (f x-r) (f x+r)))
    (hu : ∀ y, f y ∈ Icc (f x-r) (f x+r) → Critical (n+1) f y → y = x) :
    ∃ d, 0 < d ∧ d < r ∧ ∃ (A : Level n f (f x-d)) (B : Level n f (f x+d)),
      Nonempty ((A.Space ⊕ Sphere n) ≃ₘ⟮𝓡 n,𝓡 n⟯ B.Space) := by
  obtain ⟨d,hd,hd',A,B,⟨C⟩⟩ := N.small_crossing h
    (show n+1-N.index = n+1 by omega) hf hr hc hu
  exact ⟨d,hd,hd',A,B,⟨C.birth.diffeo⟩⟩

theorem death (h : N.index = n+1)
    (hf : Smooth (n+1) f) {r : ℝ} (hr : 0 < r)
    (hc : IsCompact (f ⁻¹' Icc (f x-r) (f x+r)))
    (hu : ∀ y, f y ∈ Icc (f x-r) (f x+r) → Critical (n+1) f y → y = x) :
    ∃ d, 0 < d ∧ d < r ∧ ∃ (A : Level n f (f x-d)) (B : Level n f (f x+d)),
      Nonempty ((B.Space ⊕ Sphere n) ≃ₘ⟮𝓡 n,𝓡 n⟯ A.Space) := by
  obtain ⟨d,hd,hd',A,B,⟨C⟩⟩ := N.small_crossing h
    (show n+1-N.index = 0 by omega) hf hr hc hu
  exact ⟨d,hd,hd',A,B,⟨C.death.diffeo⟩⟩

end Normal

end TwoLink.External.Morse
