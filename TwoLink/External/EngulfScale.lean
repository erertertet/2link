module

public import TwoLink.External.EngulfRadial
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A smooth reciprocal scale for compression toward a two-dimensional grid

For five nonnegative squared distances to coordinate walls, consider all
ten sums over triples. A positive regularization permits even triple wall
intersections. The reciprocal scale is large enough to saturate at least
three coordinates in the limit. The constant 1 in the scale makes the
Euler inequality strict in the derivative calculation.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Grid

open Set Filter Topology
open scoped ContDiff

abbrev Triple := {s : Finset (Fin 5) // s.card = 3}

def mass (ε : ℝ) (r : Fin 5 → ℝ) (s : Triple) : ℝ := ε + ∑ i ∈ s.val, r i

def Valid (ε : ℝ) (r : Fin 5 → ℝ) : Prop := ∀ s, 0 < mass ε r s

def scale (ε : ℝ) (r : Fin 5 → ℝ) : ℝ := 1 + 3 * ∑ s : Triple, (mass ε r s)⁻¹

def slope (ε : ℝ) (r d : Fin 5 → ℝ) : ℝ :=
  3 * ∑ s : Triple, -(∑ i ∈ s.val, d i) / mass ε r s ^ 2

variable {ε : ℝ} {r d : Fin 5 → ℝ}

lemma valid_pos (hε : 0 < ε) (hr : ∀ i, 0 ≤ r i) : Valid ε r := fun _ =>
  add_pos_of_pos_of_nonneg hε (Finset.sum_nonneg fun i _ => hr i)

lemma valid_zero (hr : ∀ i, 0 ≤ r i) :
    Valid 0 r ↔ ¬∃ s : Triple, ∀ i ∈ s.val, r i = 0 := by
  constructor
  · rintro h ⟨s,hs⟩
    have e := h s
    rw [mass,Finset.sum_eq_zero hs,zero_add] at e
    exact lt_irrefl _ e
  · intro h s
    have he : ∃ i ∈ s.val, 0 < r i := by
      by_contra! hn
      exact h ⟨s,fun i hi => (hn _ hi).antisymm (hr i)⟩
    exact add_pos_of_nonneg_of_pos le_rfl (Finset.sum_pos' (fun i _ => hr i) he)

lemma scale_pos (h : Valid ε r) : 0 < scale ε r :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => (inv_pos.mpr (h i)).le))

lemma saturates (h : Valid 0 r) : ∃ s : Triple, ∀ i ∈ s.val, 1 ≤ r i * scale 0 r := by
  let p := fun i => 1 ≤ r i * scale 0 r
  suffices 3 ≤ (Finset.univ.filter p).card by
    obtain ⟨t,ht,ht'⟩ := Finset.exists_subset_card_eq this
    exact ⟨⟨t,ht'⟩,fun i hi => (Finset.mem_filter.mp (ht hi)).2⟩
  by_contra! hn
  have hn' : 3 ≤ (Finset.univ.filter fun i => ¬ p i).card := by
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
    rw [Finset.card_fin] at hh
    omega
  obtain ⟨t,ht,ht'⟩ := Finset.exists_subset_card_eq hn'
  let s : Triple := ⟨t,ht'⟩
  have hsmall : ∑ i ∈ t, r i * scale 0 r < ∑ _i ∈ t, (1:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
    exact fun i hi => not_le.mp (Finset.mem_filter.mp (ht hi)).2
  rw [← Finset.sum_mul,Finset.sum_const,ht',nsmul_eq_mul] at hsmall
  norm_num at hsmall
  have hsum : (mass 0 r s)⁻¹ ≤ ∑ j : Triple, (mass 0 r j)⁻¹ :=
    Finset.single_le_sum (f := fun j => (mass 0 r j)⁻¹)
      (fun j _ => (inv_pos.mpr (h j)).le) (Finset.mem_univ s)
  have he : 3 * (mass 0 r s)⁻¹ ≤ scale 0 r := by unfold scale; linarith
  have hl := mul_le_mul_of_nonneg_left he (h s).le
  rw [mul_left_comm,mul_inv_cancel₀ (h s).ne',mul_one,mass,zero_add] at hl
  exact hsmall.not_ge hl

lemma slope_neg (ε : ℝ) (r d : Fin 5 → ℝ) : slope ε r (-d) = -slope ε r d := by
  simp [slope,Finset.sum_neg_distrib,neg_div]

lemma slope_not_pos (hε : 0 ≤ ε) (h : Valid ε r)
    (he : ∀ i, -(r i * slope ε r d) ≤ scale ε r * d i) :
    ¬ 0 < slope ε r d := by
  intro hp
  let σ := scale ε r
  let v := slope ε r d
  have hs (s : Triple) :
      σ * (-(∑ i ∈ s.val, d i) / mass ε r s ^ 2) ≤ (mass ε r s)⁻¹ * v := by
    have ht := Finset.sum_le_sum (s := s.val) (fun i _ => he i)
    rw [Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum] at ht
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (h s))]
    have hm : (mass ε r s)⁻¹ * v * mass ε r s ^ 2 = mass ε r s * v := by
      field_simp [(h s).ne']
    rw [hm,mass,mul_neg]
    dsimp [σ,v]
    nlinarith [mul_nonneg hε hp.le]
  have ht : σ * v ≤ (σ - 1) * v := by
    calc
      _ = 3 * ∑ s : Triple, σ * (-(∑ i ∈ s.val, d i) / mass ε r s ^ 2) := by
        rw [← Finset.mul_sum,mul_left_comm]; rfl
      _ ≤ 3 * ∑ s : Triple, (mass ε r s)⁻¹ * v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hs i) (by norm_num)
      _ = _ := by rw [← Finset.sum_mul,← mul_assoc]; simp [σ,scale]
  change 0 < v at hp
  linarith

/-- Kernel test after multiplication in each coordinate by the corresponding
wall function derivative. The term involving the slope has rank at most one. -/
theorem slope_zero (hε : 0 ≤ ε) (hr : ∀ i, 0 ≤ r i) (h : Valid ε r)
    {a b : Fin 5 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, a i * d i + b i * (scale ε r * d i + r i * slope ε r d) = 0) :
    slope ε r d = 0 := by
  have core (d : Fin 5 → ℝ)
      (he : ∀ i, a i * d i + b i * (scale ε r * d i + r i * slope ε r d) = 0) :
      ¬0 < slope ε r d := by
    intro hp
    apply slope_not_pos hε h _ hp
    intro i
    by_contra! hi
    have hd : d i < 0 := neg_of_mul_neg_right
      (hi.trans_le (neg_nonpos.mpr (mul_nonneg (hr i) hp.le))) (scale_pos h).le
    have hn := mul_neg_of_pos_of_neg (ha i) hd
    have hk := mul_nonpos_of_nonneg_of_nonpos (hb i) (show
      scale ε r * d i + r i * slope ε r d ≤ 0 by linarith)
    exact (add_neg_of_neg_of_nonpos hn hk).ne (he i)
  have hn := core (-d) (fun i => by rw [slope_neg,Pi.neg_apply]; linarith [he i])
  rw [slope_neg] at hn
  exact le_antisymm (not_lt.mp (core d he)) (neg_nonpos.mp (not_lt.mp hn))

lemma scale_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {u : X → ℝ} {R : X → Fin 5 → ℝ} (hu : ContDiffAt ℝ ∞ u x)
    (hR : ∀ i, ContDiffAt ℝ ∞ (fun y => R y i) x) (h : Valid (u x) (R x)) :
    ContDiffAt ℝ ∞ (fun y => scale (u y) (R y)) x := by
  unfold scale
  refine contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sum ?_))
  intro s _
  exact (hu.add (ContDiffAt.sum fun i _ => hR i)).inv (h s).ne'

lemma scale_deriv {R : ℝ → Fin 5 → ℝ} {x : ℝ}
    (hR : ∀ i, HasDerivAt (fun y => R y i) (d i) x) (h : Valid ε (R x)) :
    HasDerivAt (fun y => scale ε (R y)) (slope ε (R x) d) x := by
  have hi (s : Triple) : HasDerivAt (fun y => (mass ε (R y) s)⁻¹)
      (-(∑ i ∈ s.val, d i) / mass ε (R x) s ^ 2) x := by
    have hd : HasDerivAt (fun y => mass ε (R y) s) (∑ i ∈ s.val, d i) x :=
      (HasDerivAt.fun_sum fun i _ => hR i).const_add ε
    exact hd.inv (h s).ne'
  exact ((HasDerivAt.fun_sum fun s _ => hi s).const_mul 3).const_add 1

end TwoLink.External.Engulf.Grid
