module

public import TwoLink.External.MorseHandleTransition
public import TwoLink.External.MorseHandleGlue

/-!
# The surgery theorem for a single Morse crossing

For index p+1 and coindex q+1, the upper regular level is diffeomorphic
to the lower level after surgery on a p-sphere. On the inserted tube,
the diffeomorphism is the upper-face parametrization. Outside the tube,
it is the translation through the regular exterior.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology SurgerySpace

variable {n p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X]
  {f : X → ℝ} {a d : ℝ} {S : Set X} {x : X}

namespace Crossing

variable {A : Level n f (a-d)} {B : Level n f (a+d)}
  (C : Crossing (p+1) (q+1) A B S)

def identification : Identification n C.lower.tube C.upper.tube :=
  ⟨C.common,C.common_param⟩

def surgery (dim : p + q + 1 = n) :
    letI := C.lower.tube.atlas dim
    C.lower.tube.Result ≃ₘ⟮𝓡 n,𝓡 n⟯ B.Space :=
  C.identification.diffeo C.lower.tube_smooth C.upper.local_diffeo dim

lemma surgery_insert (dim : p + q + 1 = n) (z : Patch q p) :
    C.surgery dim (C.lower.tube.insert z) = C.upper.tube.map z :=
  C.identification.diffeo_insert _ _ _ _

lemma surgery_exterior (dim : p + q + 1 = n) {z : C.lower.tube.old} (hz : A.incl z.val ∈ S) :
    B.incl (C.surgery dim (C.lower.tube.keep z)) = C.product.go (A.incl z.val,2*d) :=
  C.common_out hz

end Crossing

namespace Normal

variable (N : Normal (n+1) f x)

omit [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X] in
theorem lowerLevel (hf : Smooth (n+1) f) (hd : 0 < d)
    (hr : ∀ y, f y ∈ Icc (f x-d) (f x+d) → Critical (n+1) f y → y = x) :
    Level n f (f x-d) := by
  refine ⟨hf,fun y hy h => ?_⟩
  have he := hr y (by rw [hy]; constructor <;> linarith) h
  rw [he] at hy
  linarith

omit [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X] in
theorem upperLevel (hf : Smooth (n+1) f) (hd : 0 < d)
    (hr : ∀ y, f y ∈ Icc (f x-d) (f x+d) → Critical (n+1) f y → y = x) :
    Level n f (f x+d) := by
  refine ⟨hf,fun y hy h => ?_⟩
  have he := hr y (by rw [hy]; constructor <;> linarith) h
  rw [he] at hy
  linarith

variable [SecondCountableTopology X]

theorem small_crossing {k l : ℕ} (hk : N.index = k) (hl : n+1-N.index = l)
    (hf : Smooth (n+1) f) {r : ℝ} (hr : 0 < r)
    (hc : IsCompact (f ⁻¹' Icc (f x-r) (f x+r)))
    (hu : ∀ y, f y ∈ Icc (f x-r) (f x+r) → Critical (n+1) f y → y = x) :
    ∃ d, 0 < d ∧ d < r ∧ ∃ (A : Level n f (f x-d)) (B : Level n f (f x+d)),
      Nonempty (Crossing k l A B (N.exterior d)) := by
  obtain ⟨d,hd,⟨P⟩⟩ := N.small_product hf hr hc hu
  have hsub : Icc (f x-d) (f x+d) ⊆ Icc (f x-r) (f x+r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h (y : X) (hy : f y ∈ Icc (f x-d) (f x+d)) := hu y (hsub hy)
  exact ⟨d,P.fits.1,hd,lowerLevel hf P.fits.1 h,upperLevel hf P.fits.1 h,N.crossing P _ _ hk hl⟩

theorem surgery (hp : N.index = p+1) (hq : n+1-N.index = q+1)
    (hf : Smooth (n+1) f) {r : ℝ} (hr : 0 < r)
    (hc : IsCompact (f ⁻¹' Icc (f x-r) (f x+r)))
    (hu : ∀ y, f y ∈ Icc (f x-r) (f x+r) → Critical (n+1) f y → y = x) :
    ∃ d, 0 < d ∧ d < r ∧ ∃ (A : Level n f (f x-d)) (B : Level n f (f x+d))
      (T : Tube A.Space p q), T.Smooth n ∧ ∃ dim : p + q + 1 = n,
        letI := T.atlas dim
        Nonempty (T.Result ≃ₘ⟮𝓡 n,𝓡 n⟯ B.Space) := by
  obtain ⟨d,hd,hd',A,B,⟨C⟩⟩ := N.small_crossing hp hq hf hr hc hu
  have dim : p+q+1 = n := by omega
  exact ⟨d,hd,hd',A,B,C.lower.tube,C.lower.tube_smooth,dim,⟨C.surgery dim⟩⟩

end Normal

end TwoLink.External.Morse
