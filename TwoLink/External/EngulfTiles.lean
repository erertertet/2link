module

public import TwoLink.External.EngulfLattice
public import TwoLink.External.EngulfPlate

/-!
# Axis-parallel tiles of the target grid

The half-integer coordinates of a point determine its smallest face.
We keep all tiles inside a bounded box, so there are only finitely many
and every face of a retained tile is retained.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Function Metric Grid
open scoped ContDiff Manifold

@[ext] structure Tile where
  index : Fin 5 → ℤ
  free : Finset (Fin 5)

namespace Tile

def low (q : Tile) (i : Fin 5) : ℝ := (q.index i:ℝ) + 1/2

def space (q : Tile) : Set (E 5) :=
  {x | ∀ i, q.low i ≤ x i ∧ x i ≤ q.low i + 1 ∧ (i ∉ q.free → x i = q.low i)}

def dim (q : Tile) := q.free.card

def fits (R : ℝ) (q : Tile) : Prop := ∀ x ∈ q.space, ‖x‖ ≤ R

def grid (R : ℝ) (p : ℕ) : Set Tile := {q | q.fits R ∧ q.dim ≤ p}

open Classical in
def code (x : E 5) : Tile where
  index := fun i => ⌊x i - 1/2⌋
  free := Finset.univ.filter (fun i => ¬∃ n : ℤ, x i = (n:ℝ) + 1/2)

lemma movable (x : E 5) (i : Fin 5) :
    i ∈ (code x).free ↔ ¬∃ n : ℤ, x i = (n:ℝ) + 1/2 := by simp [code]

lemma corner (q : Tile) : WithLp.toLp 2 (q.low) ∈ q.space := by
  intro i
  exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one,fun _ => rfl⟩

lemma finite_grid (R : ℝ) (p : ℕ) : (grid R p).Finite := by
  let N := ⌈R+1⌉
  let J := Icc (-N) N
  have : Finite J := (finite_Icc _ _).to_subtype
  have hb (q : grid R p) (i : Fin 5) : q.val.index i ∈ J := by
    have hl : ‖q.val.low i‖ ≤ R :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (q.val.low) : E 5) i).trans (q.property.1 _ q.val.corner)
    rw [low,Real.norm_eq_abs,abs_le] at hl
    have hh : |(q.val.index i:ℝ)| ≤ (N:ℝ) := by
      rw [abs_le]
      have he : R+1 ≤ (N:ℝ) := Int.le_ceil _
      constructor <;> linarith
    exact abs_le.mp (by exact_mod_cast hh)
  let f : grid R p → (Fin 5 → J) × Finset (Fin 5) :=
    fun q => (fun i => ⟨q.val.index i,hb q i⟩,q.val.free)
  apply Finite.of_injective f
  intro q t he
  exact Subtype.ext (Tile.ext
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst he) i))
    (congrArg Prod.snd he))

variable {x y : E 5} {q : Tile} {R : ℝ}

lemma close (hx : x ∈ q.space) (hy : y ∈ q.space) : dist x y ≤ 3 := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by norm_num,le_trans (b := ∑ _i : Fin 5, (1:ℝ)^2)
    (Finset.sum_le_sum fun i _ => ?_) (by norm_num)⟩
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖x i - y i‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(hx i).1,(hx i).2.1,(hy i).1,(hy i).2.1]

lemma code_mem (x : E 5) : x ∈ (code x).space := by
  intro i
  have hl := Int.floor_le (x i - 1/2)
  have hu := Int.lt_floor_add_one (x i - 1/2)
  change _ ≤ _ ∧ _ ≤ _ ∧ (i ∉ (code x).free → x i = _)
  refine ⟨?_,?_,?_⟩
  · dsimp [low,code]; linarith
  · dsimp [low,code]; linarith
  · rw [movable,not_not]
    rintro ⟨n,he⟩
    dsimp [low,code]
    rw [he,add_sub_cancel_right,Int.floor_intCast]

lemma code_free (hx : x ∈ q.space) : (code x).free ⊆ q.free := by
  intro i hi
  by_contra hf
  exact (movable x i).mp hi ⟨q.index i,(hx i).2.2 hf⟩

lemma code_index (hx : x ∈ q.space) {i : Fin 5} (hi : i ∈ (code x).free) :
    (code x).index i = q.index i := by
  obtain ⟨hl,hu,_⟩ := hx i
  have hn : x i ≠ q.low i + 1 := by
    intro he
    apply (movable x i).mp hi
    refine ⟨q.index i + 1,?_⟩
    rw [he,low,Int.cast_add,Int.cast_one]
    ring
  unfold low at hl hu hn
  exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith [hu.lt_of_ne hn]⟩

lemma face_subset (hx : x ∈ q.space) : (code x).space ⊆ q.space := by
  intro y hy i
  by_cases hi : i ∈ (code x).free
  · have he : (code x).low i = q.low i := by rw [low,low,code_index hx hi]
    rw [← he]
    exact ⟨(hy i).1,(hy i).2.1,fun h => (h (code_free hx hi)).elim⟩
  rw [(hy i).2.2 hi,← ((code_mem x) i).2.2 hi]
  exact hx i

lemma code_dim (hx : x ∈ lattice (1/2)) : (code x).dim ≤ 2 := by
  obtain ⟨s,hs⟩ := hx
  have hi : (code x).free ⊆ s.valᶜ := fun i h => Finset.mem_compl.mpr
    (fun hh => (movable x i).mp h (hs i hh))
  have hc := Finset.card_le_card hi
  rw [Finset.card_compl,s.property,Fintype.card_fin] at hc
  exact hc

lemma covers (hx : x ∈ lattice (1/2)) (hr : ‖x‖ ≤ R) : code x ∈ grid (R+3) 2 := by
  refine ⟨fun y hy => ?_,code_dim hx⟩
  have hd := dist_triangle y x 0
  rw [dist_zero_right,dist_zero_right] at hd
  linarith [close hy (code_mem x)]

lemma on_grid (hd : q.dim ≤ 2) (hx : x ∈ q.space) : x ∈ lattice (1/2) := by
  have h : 3 ≤ q.freeᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    unfold dim at hd
    omega
  obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq h
  exact ⟨⟨s,he⟩,fun i hi => ⟨q.index i,(hx i).2.2 (Finset.mem_compl.mp (hs hi))⟩⟩

lemma from_interior (hx : x ∈ q.space)
    (h : ∀ i ∈ q.free, q.low i < x i ∧ x i < q.low i + 1) : q.space ⊆ (code x).space := by
  intro y hy i
  by_cases hi : i ∈ q.free
  · obtain ⟨hl,hu⟩ := h i hi
    unfold low at hl hu
    have hm : i ∈ (code x).free := by
      rw [movable]
      rintro ⟨n,hn⟩
      have h₁ : q.index i < n := by exact_mod_cast (show (q.index i:ℝ) < n by linarith)
      have h₂ : n < q.index i + 1 := by
        exact_mod_cast (show (n:ℝ) < (q.index i:ℝ) + 1 by linarith)
      omega
    rw [low,code_index hx hm]
    exact ⟨(hy i).1,(hy i).2.1,fun e => (e hm).elim⟩
  rw [(hy i).2.2 hi,← (hx i).2.2 hi]
  exact code_mem x i

end Tile

end TwoLink.External.Engulf
