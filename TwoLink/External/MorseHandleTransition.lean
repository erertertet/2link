module

public import TwoLink.External.MorseHandleExterior

/-!
# The polar transition on a Morse crossing

Positive and negative shifts provide inverse diffeomorphisms of the
complements of the two cores. On the full punctured tube the resulting
identification is exactly the surgery flip.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Crossing

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology SurgerySpace Hyperbola

variable {n p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a d : ℝ} {S : Set X}
  {A : Level n f (a-d)} {B : Level n f (a+d)}
  (C : Crossing (p+1) (q+1) A B S)

lemma lo {y : X} (hy : y ∈ S) (he : f y = a-d) :
    Routed (n+1) f S 1 C.product.go C.product.back (y,2*d) := by
  have := C.lower.pos
  exact C.product.forward _ ⟨hy,by rw [mem_preimage,he]; constructor <;> linarith⟩ _
    (by constructor <;> linarith)

lemma hi {y : X} (hy : y ∈ S) (he : f y = a+d) :
    Routed (n+1) f S (-1) C.product.back C.product.go (y,2*d) := by
  have := C.lower.pos
  exact C.product.reverse _ ⟨hy,by rw [mem_preimage,he]; constructor <;> linarith⟩ _
    (by constructor <;> linarith)

def advance : ExteriorMap C.lower C.upper where
  map y := C.product.go (y,2*d)
  level y hy he := by
    rw [(C.lo hy he).1.height]
    simp only [he]
    ring
  side _ hy he := (C.lo hy he).mem hy
  smooth y hy he := (C.lo hy he).1.smooth.comp y
    (f := fun z => (z,2*d)) (contMDiffAt_id.prodMk contMDiffAt_const)
  match_flip y hy he := by
    filter_upwards [C.forward y hy he] with z hz
    rintro u hu rfl
    rw [hz,C.lower.read_param,(cap_flip C.lower.pos hu).2,C.draw_swap,Prod.swap_swap]
    rfl

def retreat : ExteriorMap C.upper C.lower where
  map y := C.product.back (y,2*d)
  level y hy he := by
    rw [(C.hi hy he).1.height]
    simp only [he]
    ring
  side _ hy he := (C.hi hy he).mem hy
  smooth y hy he := (C.hi hy he).1.smooth.comp y
    (f := fun z => (z,2*d)) (contMDiffAt_id.prodMk contMDiffAt_const)
  match_flip y hy he := by
    filter_upwards [C.reverse y hy he] with z hz
    rintro u hu rfl
    rw [hz,C.read_swap,C.upper.read_param,(cap_flip_reverse C.upper.pos hu).2]
    rfl

variable [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X]

def common : C.lower.tube.old ≃ₘ⟮𝓡 n,𝓡 n⟯ C.upper.tube.old :=
  C.advance.equiv C.retreat
    (fun _ hy he => (C.lo hy he).1.cancel)
    (fun _ hy he => (C.hi hy he).1.cancel)

lemma common_param (u : Patch p q) (hu : C.lower.tube.map u ∈ C.lower.tube.old) :
    (C.common ⟨C.lower.tube.map u,hu⟩).val = C.upper.tube.map (flip u) :=
  C.advance.across_param u hu

lemma common_out {y : C.lower.tube.old} (hy : A.incl y.val ∈ S) :
    B.incl (C.common y).val = C.product.go (A.incl y.val,2*d) :=
  C.advance.across_out hy

end TwoLink.External.Morse.Crossing
