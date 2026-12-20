module

public import TwoLink.External.MorsePassageBasic

/-!
# Backward projection in a passage

The fallback value is used only outside the band. All formulas agree
on neighborhoods of the actual band, independently of the fallback.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  [IsManifold (𝓡 (n+1)) ∞ X] {f : X → ℝ} {a b c : ℝ}
  {A : Level n f a} {B : Level n f b} {C : Level n f c}
  {L : EndShift (n+1) f a} {R : EndShift (n+1) f b} {S : EndShift (n+1) f c}

namespace Passage

variable (P : Passage A B L R) (Q : Passage B C R S) {x : X}

lemma go_smooth (u : A.Space) {t : ℝ} (ht : t ∈ Icc a b) :
    ContMDiffAt (timeModel n) (𝓡 (n+1)) ∞ P.go (u,t) :=
  (P.forward _ _ ht).self_of_nhds.1

lemma go_height (u : A.Space) {t : ℝ} (ht : t ∈ Icc a b) : f (P.go (u,t)) = t :=
  (P.forward _ _ ht).self_of_nhds.2.1

lemma back_go (u : A.Space) {t : ℝ} (ht : t ∈ Icc a b) : P.back (P.go (u,t)) = A.incl u :=
  (P.forward _ _ ht).self_of_nhds.2.2

lemma back_smooth (hx : f x ∈ Icc a b) : ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ P.back x :=
  (P.reverse _ hx).self_of_nhds.1

def read (u : A.Space) (x : X) : A.Space :=
  if h : f (P.back x) = a then A.point _ h else u

lemma read_eq (u : A.Space) {v : A.Space} (hx : P.back x = A.incl v) :
    P.read u x = v := by
  have h : f (P.back x) = a := by rw [hx,A.height]
  rw [read,dite_eq_left h]
  exact A.injective hx

lemma read_near (u : A.Space) (hx : f x ∈ Icc a b) :
    ∀ᶠ y in 𝓝 x, A.incl (P.read u y) = P.back y ∧ P.go (P.read u y,f y) = y := by
  filter_upwards [P.reverse _ hx] with y hy
  obtain ⟨v,hv,hv'⟩ := hy.2
  rw [P.read_eq _ hv]
  exact ⟨hv.symm,hv'⟩

lemma read_smooth (u : A.Space) (hx : f x ∈ Icc a b) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ (P.read u) x :=
  A.lift_smooth ((P.back_smooth hx).congr_of_eventuallyEq
    ((P.read_near u hx).mono fun _ h => h.1))

lemma read_go (u v : A.Space) {t : ℝ} (ht : t ∈ Icc a b) :
    P.read u (P.go (v,t)) = v := P.read_eq _ (P.back_go v ht)

lemma coordinates (hx : f x ∈ Icc a b) :
    ∃ u : A.Space, P.back x = A.incl u ∧ P.go (u,f x) = x :=
  (P.reverse _ hx).self_of_nhds.2

variable {z : ℝ} (D : Level n f z) (j : A.Space × ℝ → D.Space)

def retarget (x : X) : X :=
  if h : f (P.back x) = a then D.incl (j (A.point _ h,f x)) else x

lemma retarget_eq {u : A.Space} (h : P.back x = A.incl u) :
    P.retarget D j x = D.incl (j (u,f x)) := by
  have he : f (P.back x) = a := by rw [h,A.height]
  rw [retarget,dite_eq_left he,show A.point _ he = u from A.injective h]

lemma retarget_smooth {u : A.Space} (hx : f x ∈ Icc a b) (h : P.back x = A.incl u)
    (hj : ContMDiffAt (timeModel n) (𝓡 n) ∞ j (u,f x)) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ (P.retarget D j) x := by
  have he : ContMDiffAt (timeModel n) (𝓡 n) ∞ j (P.read u x,f x) := by
    rw [P.read_eq _ h]
    exact hj
  have hp := he.comp x ((P.read_smooth u hx).prodMk (A.smooth x))
  apply ((D.incl_smooth _).comp x hp).congr_of_eventuallyEq
  filter_upwards [P.read_near u hx] with y hy
  exact P.retarget_eq D j hy.1.symm

end Passage
end TwoLink.External.Morse
