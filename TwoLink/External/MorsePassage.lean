module

public import TwoLink.External.MorseFlowCollar
public import TwoLink.External.MorseLevelProduct

/-!
# Passage through a regular band

The second argument of the forward map is absolute height. Its inverse
records the starting point in the ambient manifold, which also permits
empty levels. Both identities hold on neighborhoods of the closed band.
The two end shifts prescribe the collars for composition.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  [IsManifold (𝓡 (n+1)) ∞ X] {f : X → ℝ} {a b c : ℝ}

structure Passage (A : Level n f a) (B : Level n f b)
    (L : EndShift (n+1) f a) (R : EndShift (n+1) f b) where
  ab : a < b
  e : A.Space ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ B.Space
  go : A.Space × ℝ → X
  back : X → X
  forward : ∀ u : A.Space, ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 (u,t),
    ContMDiffAt (timeModel n) (𝓡 (n+1)) ∞ go q ∧ f (go q) = q.2 ∧ back (go q) = A.incl q.1
  reverse : ∀ y, f y ∈ Icc a b → ∀ᶠ z in 𝓝 y,
    ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ back z ∧
    ∃ u : A.Space, back z = A.incl u ∧ go (u,f z) = z
  start : ∀ u : A.Space, ∀ᶠ q in 𝓝 (u,a), go q = L.lift.go (A.incl q.1,q.2-a)
  finish : ∀ u : A.Space, ∀ᶠ q in 𝓝 (u,b), go q = R.lift.go (B.incl (e q.1),q.2-b)

namespace Passage

variable {A : Level n f a} {B : Level n f b}
  {L : EndShift (n+1) f a} {R : EndShift (n+1) f b} (P : Passage A B L R)

lemma start_eq (u : A.Space) : P.go (u,a) = A.incl u := by
  rw [(P.start u).self_of_nhds,sub_self,L.lift.center _ (L.covers _ (A.height u))]

lemma finish_eq (u : A.Space) : P.go (u,b) = B.incl (P.e u) := by
  rw [(P.finish u).self_of_nhds,sub_self,R.lift.center _ (R.covers _ (B.height (P.e u)))]

lemma back_end (v : B.Space) : P.back (B.incl v) = A.incl (P.e.symm v) := by
  have he := (P.forward (P.e.symm v) b (right_mem_Icc.mpr P.ab.le)).self_of_nhds.2.2
  rwa [P.finish_eq,P.e.apply_symm_apply] at he

end Passage
end TwoLink.External.Morse
