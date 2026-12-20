module

public import TwoLink.External.MorseOrderUpper

/-!
# The preceding trace of a descending one-handle

The trace consists of two points. A cutoff which is one near these
points can dominate a sufficiently narrow mask at the whole level.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

open Hyperbola

namespace Normal

variable (N : Normal n f x) {d : ℝ}

def feet (d : ℝ) := {y | y ∈ N.e.source ∧ f y = f x-d ∧ (N.e y).2 = 0}

private lemma one_sphere_finite {k : ℕ} (hk : k = 1) (hd : 0 ≤ d) :
    {v : E k | ‖v‖^2 = d}.Finite := by
  subst k
  have hm : MapsTo (fun v : E 1 => v 0) {v | ‖v‖^2 = d} {Real.sqrt d,-Real.sqrt d} := by
    intro v hv
    have he : (v 0)^2 = (Real.sqrt d)^2 := by
      rw [Real.sq_sqrt hd]
      simpa [EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs] using (show ‖v‖^2 = d from hv)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  apply Set.Finite.of_injOn hm _ (Set.finite_singleton _ |>.insert _)
  intro v _ u _ h
  ext i
  fin_cases i
  exact h

lemma finite_feet (hi : N.index = 1) (hd : 0 ≤ d) : (N.feet d).Finite := by
  have hm : MapsTo (fun y => (N.e y).1) (N.feet d) {v : E N.index | ‖v‖^2 = d} := by
    intro y hy
    have he := N.chart_height hy.1
    rw [height,hy.2.2,hy.2.1,norm_zero] at he
    change ‖(N.e y).1‖^2 = d
    linarith
  apply Set.Finite.of_injOn hm _ (one_sphere_finite hi hd)
  intro y hy z hz he
  exact N.e.toPartialEquiv.injOn hy.1 hz.1 (Prod.ext he (hy.2.2.trans hz.2.2.symm))

lemma narrow (hf : Smooth n f) (hd : N.Fits (4*d)) {b : X → ℝ}
    (h : ∀ y ∈ N.feet d, ∀ᶠ z in 𝓝 y, b z = 1) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ y ∈ N.buffer d, f y = f x-d →
      (∀ᶠ z in 𝓝 y, b z = 1) ∨ 2*δ < ‖(N.e y).2‖^2 := by
  apply (N.buffer_compact hd).eventually_forall_of_forall_eventually
  intro y hy
  have hm := N.buffer_subset hd hy
  by_cases he : f y = f x-d
  · by_cases hz : (N.e y).2 = 0
    · exact (continuousAt_snd.eventually (h _ ⟨hm,he,hz⟩).eventually_nhds).mono
        fun _ ht _ => Or.inl ht
    have hp : 2*(0:ℝ) < ‖(N.e y).2‖^2 := by simpa using
      (show 0 < ‖(N.e y).2‖^2 from sq_pos_of_pos (norm_pos_iff.mpr hz))
    have hc : ContinuousAt (fun z => ‖(N.e z).2‖^2) y := (N.upper_norm hm).continuousAt
    obtain ⟨r,hr,hr'⟩ := exists_between hp
    have ha : ContinuousAt (fun z : ℝ × X => 2*z.1) (0,y) :=
      continuousAt_const.mul continuousAt_fst
    have hb : ContinuousAt (fun z : ℝ × X => ‖(N.e z.2).2‖^2) (0,y) :=
      hc.comp (f := Prod.snd) (x := ((0:ℝ),y)) continuousAt_snd
    filter_upwards [ha.eventually (gt_mem_nhds hr),hb.eventually (lt_mem_nhds hr')]
      with q hq hh _
    exact Or.inr (lt_trans hq hh)
  have ha : ContinuousAt (fun z : ℝ × X => f z.2) (0,y) :=
    (hf.continuous.comp continuous_snd).continuousAt
  filter_upwards [ha.eventually (eventually_ne_nhds he)] with q hq h
  exact (hq h).elim

variable [IsManifold (𝓡 n) ∞ X] [T2Space X]

lemma upper_fit (hf : Smooth n f) (hd : N.Fits (4*d)) {b : X → ℝ}
    (h : ∀ y ∈ N.feet d, ∀ᶠ z in 𝓝 y, b z = 1) :
    ∃ M : Mask n f (Ici (f x-d)), (∀ y, f y = f x-d → FitsAt b M.w y) ∧
      (∀ᶠ z in 𝓝 x, M.w z = 1) ∧ (∀ y, f x+d ≤ f y → M.w y = 0) := by
  have hp : 0 < d := by linarith [hd.1]
  obtain ⟨δ,hδ,hn⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 (d/2) from
    Ioo_mem_nhdsGT (half_pos hp)).and ((N.narrow hf hd h).filter_mono nhdsWithin_le_nhds)).exists
  have hs : 2*δ ≤ d := by linarith [hδ.2]
  refine ⟨N.upperMask hf hd hδ.1 hs,?_,N.upper_at hδ.1,fun _ => N.upper_vanish hδ.1 hs⟩
  intro y hy
  by_cases hb : y ∈ N.buffer d
  · rcases hn y hb hy with hu|hu
    · exact Or.inl hu
    right
    have hy' := N.buffer_subset hd hb
    filter_upwards [N.upper_eq δ hy',(N.upper_norm hy').continuousAt.eventually
      (lt_mem_nhds hu)] with z he hz
    change N.upperWeight δ z = _
    rw [he,rise_one hδ.1 (le_of_lt hz),sub_self]
  exact Or.inr (N.upper_off hf hd hδ.1 hs hy.ge hb)

end Normal
end TwoLink.External.Morse
