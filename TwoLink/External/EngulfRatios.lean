module

public import TwoLink.External.EngulfSector

/-!
# Cancellation in the grid scale

On a sector, each triple sum factors into the square of its largest
distance and a positive smooth function. Cancel the common factor in
every nonsaturated coordinate. This gives smooth formulas on the closed
parameter box, including the points representing simultaneous zeros.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Grid

open Set Topology Filter Function Real
open scoped ContDiff

abbrev Order := Equiv.Perm (Fin 5)

variable (r : Order) (s : Triple) (i : Fin 5)

def high : Fin 5 :=
  (s.val.image r).max' ((Finset.card_pos.mp (by rw [s.property]; decide)).image _)

lemma high_mem : ∃ j ∈ s.val, r j = high r s :=
  Finset.mem_image.mp (Finset.max'_mem _ _)

lemma le_high (h : i ∈ s.val) : r i ≤ high r s :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ h)

def radius (u : E 5) (i : Fin 5) := wall (suffix (r i) u)

def weight (u : E 5) : ℝ :=
  block (Finset.Ico (r i) (high r s)) u ^ 2 * coeff (suffix (r i) u)

def total (u : E 5) : ℝ := ∑ j ∈ s.val, weight r s j u

lemma weight_smooth : ContDiff ℝ ∞ (weight r s i) :=
  ((block_smooth _).pow 2).mul (coeff_smooth.comp (block_smooth _))

lemma total_smooth (u : E 5) : ContDiffAt ℝ ∞ (total r s) u :=
  ContDiffAt.sum fun i _ => (weight_smooth r s i).contDiffAt

variable {u : E 5}

lemma total_pos (h : u ∈ sector) : 0 < total r s u := by
  obtain ⟨j,hj,he⟩ := high_mem r s
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (sq_nonneg _) (coeff_pos (h.2.1 _)).le
  · refine ⟨j,hj,?_⟩
    rw [weight,he,Finset.Ico_self,block,Finset.prod_empty,one_pow,one_mul]
    exact coeff_pos (h.2.1 _)

lemma weight_eq (h : r i ≤ high r s) (u : E 5) :
    radius r u i = weight r s i u * suffix (high r s) u ^ 2 := by
  rw [radius,wall_coeff,weight]
  nth_rw 1 [suffix_split h u]
  ring

lemma total_eq (u : E 5) :
    mass 0 (radius r u) s = total r s u * suffix (high r s) u ^ 2 := by
  rw [mass,zero_add,total,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => weight_eq r s i (le_high r s i hi) u

lemma ratio_eq (h : Valid 0 (radius r u)) (hi : r i ≤ high r s) :
    weight r s i u / total r s u = radius r u i * (mass 0 (radius r u) s)⁻¹ := by
  have he := (h s).ne'
  rw [total_eq] at he
  rw [← div_eq_mul_inv,weight_eq r s i hi,total_eq,mul_div_mul_right _ _ (right_ne_zero_of_mul he)]

def tuned (u : E 5) : ℝ :=
  radius r u i + 3 * ∑ s : Triple, weight r s i u / total r s u

lemma tuned_smooth (h : u ∈ sector) : ContDiffAt ℝ ∞ (tuned r i) u := by
  refine (wall_smooth.contDiffAt.comp u (block_smooth _).contDiffAt).add
    (contDiffAt_const.mul (ContDiffAt.sum ?_))
  exact fun s _ => (weight_smooth r s i).contDiffAt.div (total_smooth r s u)
    (total_pos r s h).ne'

lemma tuned_eq (h : Valid 0 (radius r u)) (hi : ∀ s, r i ≤ high r s) :
    tuned r i u = radius r u i * scale 0 (radius r u) := by
  rw [tuned,scale,mul_add,mul_one,mul_left_comm (radius r u i) 3,Finset.mul_sum _ _ (radius r u i)]
  congr 2
  exact Finset.sum_congr rfl fun s _ => ratio_eq r s i h (hi s)

lemma full (hu : u ∈ sector) (h : Valid 0 (radius r u)) (hi : high r s ≤ r i) :
    1 ≤ radius r u i * scale 0 (radius r u) := by
  have hr (j : Fin 5) (hj : j ∈ s.val) : radius r u j ≤ radius r u i :=
    wall_mono (hu.2.1 _).1 (hu.2.1 _).2 (hu.2.2 ((le_high r s j hj).trans hi))
  have hm : mass 0 (radius r u) s ≤ 3 * radius r u i := by
    rw [mass,zero_add]
    have ht := Finset.sum_le_sum hr
    rw [Finset.sum_const,s.property,nsmul_eq_mul] at ht
    simpa using ht
  have hsum : (mass 0 (radius r u) s)⁻¹ ≤ ∑ j : Triple, (mass 0 (radius r u) j)⁻¹ :=
    Finset.single_le_sum (f := fun j => (mass 0 (radius r u) j)⁻¹)
      (fun j _ => (inv_pos.mpr (h j)).le) (Finset.mem_univ _)
  calc
    1 ≤ 3 * radius r u i * (mass 0 (radius r u) s)⁻¹ := by
      rw [← div_eq_mul_inv,one_le_div (h s)]
      exact hm
    _ = radius r u i * (3 * (mass 0 (radius r u) s)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold scale; linarith) (wall_nonneg _)

def amount (u : E 5) : ℝ :=
  if ∀ s, r i ≤ high r s then smoothTransition (2 * tuned r i u - 1) else 1

lemma amount_smooth (h : u ∈ sector) : ContDiffAt ℝ ∞ (amount r i) u := by
  unfold amount
  split
  · exact smoothTransition.contDiffAt.comp u
      ((contDiffAt_const.mul (tuned_smooth r i h)).sub contDiffAt_const)
  exact contDiffAt_const

lemma amount_bounds (u : E 5) : amount r i u ∈ Icc (0:ℝ) 1 := by
  rw [amount]
  split
  · exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma amount_eq (hu : u ∈ sector) (h : Valid 0 (radius r u)) :
    amount r i u = smoothTransition (2 * (radius r u i * scale 0 (radius r u)) - 1) := by
  rw [amount]
  split
  · rename_i hi
    rw [tuned_eq r i h hi]
  · rename_i hn
    push Not at hn
    obtain ⟨s,hs⟩ := hn
    exact (smoothTransition.one_of_one_le (by linarith [full r s i hu h hs.le])).symm

end TwoLink.External.Engulf.Grid
