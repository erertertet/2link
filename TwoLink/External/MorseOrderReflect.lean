module

public import TwoLink.External.MorseOrderScalar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Reversing the height interchanges the Morse index and coindex
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

def reflect (f : X → ℝ) (z : X) := 1-f z

lemma reflect_smooth (hf : Smooth n f) : Smooth n (reflect f) := contMDiff_const.sub hf

lemma reflect_critical [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f) :
    Critical n (reflect f) x ↔ Critical n f x := by
  refine critical_scalar hf (reflect_smooth hf) (u := fun t => 1-t)
    (contDiff_const.sub contDiff_id) ?_ EventuallyEq.rfl
  rw [((hasDerivAt_id' _).const_sub 1).deriv]
  simp

private lemma reflected_normal {k l : ℕ} (hk : k = n-l) (hl : l ≤ n)
    (e : PartialDiffeomorph (𝓡 n) 𝓘(ℝ,E k × E l) X (E k × E l) ∞)
    (hm : x ∈ e.source) (hz : e x = 0)
    (hh : ∀ y ∈ e.source, f y = f x + ‖(e y).2‖^2 - ‖(e y).1‖^2) :
    ∃ M : Normal n (reflect f) x, M.index = l := by
  subst k
  let D := (ContinuousLinearEquiv.prodComm ℝ (E (n-l)) (E l)).toDiffeomorph
  let F := e.trans D.toPartialDiffeomorph
  refine ⟨⟨l,hl,F,⟨hm,mem_univ (e x)⟩,?_,?_⟩,rfl⟩
  · change (e x).swap = 0
    rw [hz]
    rfl
  intro y hy
  change 1-f y = 1-f x + ‖(e y).1‖^2 - ‖(e y).2‖^2
  rw [hh _ hy.1]
  ring

lemma Normal.reflected (N : Normal n f x) :
    ∃ M : Normal n (reflect f) x, M.index = n-N.index :=
  reflected_normal (Nat.sub_sub_self N.le).symm (Nat.sub_le _ _) N.e N.mem N.zero N.formula

lemma Revalue.unreflect [IsManifold (𝓡 n) ∞ X] (hf : Smooth n f)
    (h : Revalue n (reflect f) g x (1-r)) {q : ℝ} (hq : 0 < q)
    (h₀ : ∀ z, reflect f z ≤ q → g z = reflect f z) :
    Revalue n f (reflect g) x r := by
  refine ⟨reflect_smooth h.smooth, fun _ => (reflect_critical h.smooth).trans
    ((h.critical _).trans (reflect_critical hf)),?_,?_,?_,?_,1-q,by linarith,?_⟩
  · filter_upwards [h.at_point] with z hz
    rw [reflect,hz,reflect,reflect]
    ring
  · intro z hz hn
    filter_upwards [h.elsewhere _ ((reflect_critical hf).mpr hz) hn] with y hy
    rw [reflect,hy,reflect,sub_sub_cancel]
  · intro y hy
    exact sub_pos.mpr (h.small y (by rw [reflect]; linarith))
  · intro y hy
    exact sub_lt_self _ (h.pos y (sub_pos.mpr hy))
  intro y hy
  rw [reflect,h₀ y (by rw [reflect]; linarith),reflect,sub_sub_cancel]

end TwoLink.External.Morse
