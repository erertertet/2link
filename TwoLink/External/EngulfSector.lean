module

public import TwoLink.External.EngulfShift
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Ordered distances to the coordinate walls

In one sector of the grid, all distances to the nearest coordinate walls
are successive suffix products. This gives a smooth compact parameter
domain even where several of the distances vanish simultaneously.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Grid

open Set Topology Filter Function Real
open scoped ContDiff

def coeff (u : ℝ) := 2 * π ^ 2 * sinc (u * π) ^ 2

lemma coeff_smooth : ContDiff ℝ ∞ coeff := by
  have hs : ContDiff ℝ ∞ sinc := by
    rw [sinc_eq_dslope,contDiff_iff_contDiffAt]
    exact fun _ => (Real.analyticAt_sin.dslope _).contDiffAt
  exact contDiff_const.mul ((hs.comp (contDiff_id.mul contDiff_const)).pow 2)

lemma coeff_pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/2)) : 0 < coeff u := by
  have h : 0 < sinc (u * π) := sinc_pos (by
    rw [abs_of_nonneg (mul_nonneg hu.1 pi_pos.le)]
    nlinarith [hu.2,pi_pos])
  unfold coeff
  positivity

lemma wall_coeff (u : ℝ) : wall u = u ^ 2 * coeff u := by
  have he : sin (u * π) = u * π * sinc (u * π) := by
    by_cases h : u * π = 0
    · rw [h,sin_zero,zero_mul]
    rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  rw [wall,show u*(2*π) = 2*(u*π) by ring,cos_two_mul',coeff]
  have ht := sin_sq_add_cos_sq (u * π)
  rw [he] at ht ⊢
  linear_combination -ht

lemma wall_mono {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1/2) (h : x ≤ y) : wall x ≤ wall y :=
  sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg hx (by positivity)) (by nlinarith [pi_pos])
    (mul_le_mul_of_nonneg_right h (by positivity))) _

def block (s : Finset (Fin 5)) (u : E 5) := ∏ i ∈ s, u i

def suffix (i : Fin 5) := block (Finset.Ici i)

lemma block_smooth (s : Finset (Fin 5)) : ContDiff ℝ ∞ (block s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show block ∅ = fun _ => 1 by funext u; simp [block]]
    exact contDiff_const
  | @insert i s hi ih =>
    have he : block (insert i s) = fun u => u i * block s u := by
      ext u
      exact Finset.prod_insert hi
    rw [he]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul ih

lemma suffix_split {i j : Fin 5} (h : i ≤ j) (u : E 5) :
    suffix i u = block (Finset.Ico i j) u * suffix j u := by
  have hu : Finset.Ici i = Finset.Ico i j ∪ Finset.Ici j := by
    ext k
    simp only [Finset.mem_Ici,Finset.mem_union,Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.Ico i j) (Finset.Ici j) := by
    rw [Finset.disjoint_left]
    intro k hk h'
    exact (Finset.mem_Ico.mp hk).2.not_ge (Finset.mem_Ici.mp h')
  rw [suffix,block,hu,Finset.prod_union hd]
  rfl

def sector : Set (E 5) :=
  {u | ∀ i, u i ∈ Icc (0:ℝ) 1} ∩
    ({u | ∀ i, suffix i u ∈ Icc 0 (1/2)} ∩ {u | Monotone fun i => suffix i u})

lemma compact_sector : IsCompact sector := by
  have hc : IsCompact {u : E 5 | ∀ i, u i ∈ Icc (0:ℝ) 1} := by
    have h := (isCompact_pi_infinite (s := fun _ : Fin 5 => Icc (0:ℝ) 1)
      (fun _ => isCompact_Icc)).image (PiLp.continuous_toLp 2 _)
    convert h using 1
    ext x
    exact ⟨fun hx => ⟨x.ofLp,hx,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact hx⟩
  refine hc.inter_right (IsClosed.inter ?_ ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (block_smooth _).continuous
  · change IsClosed {u : E 5 | ∀ i j, i ≤ j → suffix i u ≤ suffix j u}
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (block_smooth _).continuous (block_smooth _).continuous

lemma sector_surj (d : Fin 5 → ℝ) (hd : ∀ i, d i ∈ Icc 0 (1/2))
    (hm : Monotone d) : ∃ u ∈ sector, ∀ i, suffix i u = d i := by
  let u : E 5 := WithLp.toLp 2 (Fin.lastCases (motive := fun _ : Fin 5 => ℝ)
    (d (Fin.last 4)) (fun i => d i.castSucc / d i.succ))
  have hl : u (Fin.last 4) = d (Fin.last 4) := by simp only [u,Fin.lastCases_last]
  have hi (i : Fin 4) : u i.castSucc = d i.castSucc / d i.succ := by simp [u]
  have hc (i : Fin 5) : u i ∈ Icc (0:ℝ) 1 := by
    induction i using Fin.lastCases with
    | last => rw [hl]; exact ⟨(hd _).1,(hd _).2.trans (by norm_num)⟩
    | cast i =>
      rw [hi]
      exact ⟨div_nonneg (hd _).1 (hd _).1,
        div_le_one_of_le₀ (hm Fin.castSucc_lt_succ.le) (hd _).1⟩
  have hf (i : Fin 5) : suffix i u = d i := by
    induction i using Fin.reverseInduction with
    | last =>
      change ∏ j ∈ Finset.Ici (⊤:Fin 5), u j = d (Fin.last 4)
      rw [Finset.Ici_top,Finset.prod_singleton]
      exact hl
    | cast i ih =>
      have hs : Finset.Ioi i.castSucc = Finset.Ici i.succ := by
        ext j
        rw [Finset.mem_Ioi,Finset.mem_Ici]
        change i.val < j.val ↔ i.val + 1 ≤ j.val
        omega
      change ∏ j ∈ Finset.Ici i.castSucc, u j = d i.castSucc
      rw [← Finset.mul_prod_Ioi_eq_prod_Ici,hs,hi]
      change d i.castSucc / d i.succ * suffix i.succ u = _
      rw [ih]
      by_cases h : d i.succ = 0
      · have hh := (hm Fin.castSucc_lt_succ.le).trans_eq h
        rw [h,mul_zero]
        exact (hd _).1.antisymm hh
      exact div_mul_cancel₀ _ h
  exact ⟨u,⟨hc,fun i => (hf i).symm ▸ hd i,
    fun i j h => (hf i).le.trans ((hm h).trans_eq (hf j).symm)⟩,hf⟩

theorem sector_sort (d : Fin 5 → ℝ) (hd : ∀ i, d i ∈ Icc 0 (1/2)) :
    ∃ r : Equiv.Perm (Fin 5), ∃ u ∈ sector, ∀ i, suffix (r i) u = d i := by
  obtain ⟨u,hu,h⟩ := sector_surj _ (fun i => hd _) (Tuple.monotone_sort d)
  exact ⟨(Tuple.sort d).symm,u,hu,fun i => by rw [h,Equiv.apply_symm_apply]⟩

end TwoLink.External.Engulf.Grid
