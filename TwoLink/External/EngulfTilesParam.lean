module

public import TwoLink.External.EngulfTiles
public import TwoLink.External.EngulfSweepBox

/-!
# Smooth parametrizations and faces of the grid tiles

The affine parametrization of each tile extends over its whole affine
plane with a smooth left inverse. Boundary points lie on tiles of lower
dimension. Any tile meeting the relative interior contains the whole tile.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Tile

open Set Filter Topology Function Metric Grid
open scoped ContDiff Manifold

variable {q : Tile} {p : ℕ} (h : q.dim = p)

def order : q.free ≃ Fin p := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)

def param (x : E p) : E 5 := WithLp.toLp 2 fun i =>
  if hi : i ∈ q.free then q.low i + (x (order h ⟨i,hi⟩) + 1) / 2 else q.low i

def project (x : E 5) : E p := WithLp.toLp 2 fun i =>
  2 * (x ((order h).symm i).val - q.low ((order h).symm i).val) - 1

lemma param_moving (x : E p) {i : Fin 5} (hi : i ∈ q.free) :
    param h x i = q.low i + (x (order h ⟨i,hi⟩) + 1) / 2 := by
  simp [param,hi]

lemma param_fixed (x : E p) {i : Fin 5} (hi : i ∉ q.free) : param h x i = q.low i := by
  simp [param,hi]

lemma param_smooth : ContDiff ℝ ∞ (param h) := by
  rw [contDiff_piLp]
  intro i
  by_cases hi : i ∈ q.free
  · simp only [param_moving h _ hi]
    exact contDiff_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (order h ⟨i,hi⟩)).contDiff.add contDiff_const).div_const _)
  · simp only [param_fixed h _ hi]
    exact contDiff_const

lemma project_smooth : ContDiff ℝ ∞ (project h) := by
  rw [contDiff_piLp]
  intro i
  exact (contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) ((order h).symm i).val).contDiff.sub contDiff_const)).sub
      contDiff_const

lemma project_param : LeftInverse (project h) (param h) := by
  intro x
  ext i
  rw [project]
  dsimp only
  rw [param_moving h _ ((order h).symm i).property,Equiv.apply_symm_apply]
  ring

lemma regular (x : E p) : Injective (mfderiv (𝓡 p) (𝓡 5) (param h) x) := by
  have hm := mfderiv_comp x ((project_smooth h).contMDiff _ |>.mdifferentiableAt (by simp))
    ((param_smooth h).contMDiff _ |>.mdifferentiableAt (by simp))
  rw [(project_param h).id,mfderiv_id] at hm
  intro v w he
  have he' := congrArg (mfderiv (𝓡 5) (𝓡 p) (project h) (param h x)) he
  change ((mfderiv (𝓡 5) (𝓡 p) (project h) (param h x)).comp
    (mfderiv (𝓡 p) (𝓡 5) (param h) x)) v =
    ((mfderiv (𝓡 5) (𝓡 p) (project h) (param h x)).comp
    (mfderiv (𝓡 p) (𝓡 5) (param h) x)) w at he'
  rw [← hm] at he'
  exact he'

lemma param_mem {x : E p} (hx : x ∈ box p) : param h x ∈ q.space := by
  intro i
  by_cases hi : i ∈ q.free
  · rw [param_moving h _ hi]
    have hm := abs_le.mp (hx (order h ⟨i,hi⟩))
    exact ⟨by linarith,by linarith,fun he => (he hi).elim⟩
  rw [param_fixed h _ hi]
  exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one,fun _ => rfl⟩

lemma param_image : param h '' box p = q.space := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact param_mem h hx
  intro x hx
  refine ⟨project h x,?_,?_⟩
  · intro i
    rw [project,abs_le]
    dsimp only
    have ht := hx ((order h).symm i).val
    constructor <;> linarith [ht.1,ht.2.1]
  · ext i
    by_cases hi : i ∈ q.free
    · rw [param_moving h _ hi,project]
      simp only [Equiv.symm_apply_apply]
      ring
    rw [param_fixed h _ hi]
    exact ((hx i).2.2 hi).symm

lemma space_compact (q : Tile) : IsCompact q.space := by
  rw [← param_image (show q.dim = q.dim from rfl)]
  exact (box_compact _).image (param_smooth _).continuous

lemma thin (q : Tile) {R : ℝ} (hf : q.fits R) (hd : q.dim ≤ 2) : Thin q.space := by
  apply (lattice_thin (1/2) R).subset q.space_compact
  intro x hx
  exact ⟨on_grid hd hx,by rw [mem_closedBall,dist_zero_right]; exact hf x hx⟩

lemma singleton (h₀ : q.dim = 0) : q.space = {WithLp.toLp 2 q.low} := by
  apply Subset.antisymm
  · intro x hx
    have he := Finset.card_eq_zero.mp (show q.free.card = 0 from h₀)
    exact show x = WithLp.toLp 2 q.low by
      ext i
      exact (hx i).2.2 (by simp [he])
  exact singleton_subset_iff.mpr q.corner

lemma overlaps {x : E p} (hx : x ∈ interior (box p)) {t : Tile} (ht : param h x ∈ t.space) :
    q.space ⊆ t.space := by
  apply Subset.trans _ (face_subset ht)
  apply from_interior (param_mem h (interior_subset hx))
  intro i hi
  rw [param_moving h _ hi]
  have hm := abs_lt.mp (box_inside.mp hx (order h ⟨i,hi⟩))
  constructor <;> linarith

lemma boundary {x : E p} (hx : x ∈ frontier (box p)) : (code (param h x)).dim < p := by
  obtain ⟨hx,i,hi⟩ := box_frontier.mp hx
  have hs := code_free (param_mem h hx)
  refine lt_of_lt_of_eq ?_ h
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hs]
  let j := (order h).symm i
  refine ⟨j.val,j.property,?_⟩
  rw [movable,not_not,param_moving _ _ j.property,show order h j = i by simp [j]]
  rcases (abs_eq (show (0:ℝ) ≤ 1 from zero_le_one)).mp hi with h'|h'
  · refine ⟨q.index j.val+1,?_⟩
    rw [low,h',Int.cast_add,Int.cast_one]
    ring
  · exact ⟨q.index j.val,by rw [low,h']; ring⟩

end TwoLink.External.Engulf.Tile
