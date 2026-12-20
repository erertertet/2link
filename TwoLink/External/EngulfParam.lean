module

public import TwoLink.External.EngulfRatios

/-!
# Compact parametrizations of the source and displacement of a grid move

Bounded subsets require only finitely many unit boxes, choices of nearest
walls, and orderings of distances. For each choice, one compact sector
parametrizes both the input and its displacement smoothly.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Grid

open Set Topology Filter Function Real Metric
open scoped ContDiff

abbrev Label (R : ℝ) :=
  (Fin 5 → Icc (-⌈R+1⌉) ⌈R+1⌉) × (Fin 5 → Bool) × Order

namespace Label

variable {R : ℝ} (l : Label R)

def center (i : Fin 5) : ℝ := ((l.1 i).val:ℝ) + 1/2

def point (u : E 5) : E 5 := WithLp.toLp 2 fun i =>
  if l.2.1 i then ((l.1 i).val:ℝ) + suffix (l.2.2 i) u
  else ((l.1 i).val:ℝ) + 1 - suffix (l.2.2 i) u

def velocity (u : E 5) : E 5 :=
  WithLp.toLp 2 fun i => (l.center i - l.point u i) * amount l.2.2 i u

lemma point_smooth : ContDiff ℝ ∞ l.point := by
  rw [contDiff_piLp]
  intro i
  unfold point
  cases h : l.2.1 i <;> simp only [h, Bool.false_eq_true, ite_false, ite_true]
  · exact contDiff_const.sub (block_smooth _)
  · exact contDiff_const.add (block_smooth _)

variable {u : E 5}

lemma velocity_smooth (h : u ∈ sector) : ContDiffAt ℝ ∞ l.velocity u := by
  rw [contDiffAt_piLp]
  intro i
  have hp : ContDiffAt ℝ ∞ (fun u => l.point u i) u :=
    (contDiffAt_piLp _).mp l.point_smooth.contDiffAt i
  exact (contDiffAt_const.sub hp).mul (amount_smooth _ _ h)

lemma offset_le (h : u ∈ sector) (i : Fin 5) : |l.center i - l.point u i| ≤ 1 := by
  have h₁ := (h.2.1 (l.2.2 i)).1
  have h₂ := (h.2.1 (l.2.2 i)).2
  rw [abs_le,center,point]
  dsimp only
  split <;> constructor <;> linarith

lemma velocity_bound (h : u ∈ sector) : ‖l.velocity u‖ ≤ 3 := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by norm_num,le_trans (b := ∑ _i : Fin 5, (1:ℝ)^2)
    (Finset.sum_le_sum fun i _ => ?_) (by norm_num)⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  have ha := amount_bounds l.2.2 i u
  rw [Real.norm_eq_abs,velocity]
  dsimp only
  rw [abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha.2).trans (l.offset_le h i)

lemma point_wall (u : E 5) (i : Fin 5) : wall (l.point u i) = radius l.2.2 u i := by
  let z := suffix (l.2.2 i) u
  let n := (l.1 i).val
  rw [point,radius,wall,wall]
  dsimp only
  split
  · rw [show ((n:ℝ) + z) * (2 * π) = z * (2 * π) + (n:ℝ) * (2*π) by ring,
      cos_add_int_mul_two_pi]
  · rw [show ((n:ℝ) + 1 - z) * (2 * π) =
        -(z * (2 * π)) + (↑(n+1 : ℤ):ℝ) * (2*π) by push_cast; ring,
      cos_add_int_mul_two_pi,cos_neg]

lemma shift_eq (h : u ∈ sector) (hf : ∀ i, ⌊l.point u i⌋ = (l.1 i).val)
    (hn : l.point u ∉ lattice 0) : shift 0 (l.point u) = l.velocity u := by
  have hr : radii (l.point u) = radius l.2.2 u := funext (l.point_wall u)
  have hv := (regular_iff _).mpr hn
  rw [hr] at hv
  ext i
  rw [shift_apply,drift,middle,hf,gate,hr,l.point_wall,velocity]
  dsimp only
  rw [amount_eq _ _ h hv]
  rfl

end Label

lemma boxed {R : ℝ} {x : E 5} (hx : x ∈ closedBall (0:E 5) R) (hn : x ∉ lattice 0) :
    ∃ l : Label R, ∃ u ∈ sector, l.point u = x ∧ shift 0 x = l.velocity u := by
  rw [mem_closedBall,dist_zero_right] at hx
  have hN (i : Fin 5) : ⌊x i⌋ ∈ Icc (-⌈R+1⌉) ⌈R+1⌉ := by
    have hh := (PiLp.norm_apply_le x i).trans hx
    rw [Real.norm_eq_abs,abs_le] at hh
    have h : |(⌊x i⌋:ℝ)| ≤ (⌈R+1⌉:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (x i),Int.lt_floor_add_one (x i),Int.le_ceil (R+1)]
    exact abs_le.mp (by exact_mod_cast h)
  let a := fun i => x i - (⌊x i⌋:ℝ)
  let d := fun i => min (a i) (1 - a i)
  have hd (i : Fin 5) : d i ∈ Icc 0 (1/2) := by
    have hj : a i ∈ Icc 0 1 := by
      unfold a
      constructor <;> linarith [Int.floor_le (x i),Int.lt_floor_add_one (x i)]
    exact ⟨le_min hj.1 (sub_nonneg.mpr hj.2),min_le_iff.mpr (by
      rcases le_total (a i) (1/2) with h|h
      · exact Or.inl h
      · exact Or.inr (by linarith))⟩
  obtain ⟨r,u,hu,he⟩ := sector_sort d hd
  let l : Label R :=
    ⟨fun i => ⟨_,hN i⟩,fun i => decide (a i ≤ 1 - a i),r⟩
  have hp : l.point u = x := by
    ext i
    simp only [Label.point,l,decide_eq_true_eq,he]
    split
    · rename_i hi
      rw [show d i = a i from min_eq_left hi]
      unfold a
      ring
    · rename_i hi
      rw [show d i = 1 - a i from min_eq_right (not_le.mp hi).le]
      unfold a
      ring
  refine ⟨l,u,hu,hp,?_⟩
  rw [← hp]
  exact l.shift_eq hu (by rw [hp]; exact fun _ => rfl) (by rwa [hp])

end TwoLink.External.Engulf.Grid
