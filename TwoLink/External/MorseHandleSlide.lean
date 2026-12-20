module

public import TwoLink.External.MorseHandleCut

/-!
# The standard motion in normal coordinates

Near the wall, move in the height direction while keeping both radial
directions and the product of the squared radii fixed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Normal

open scoped ContDiff Topology Manifold
open Set Filter Manifold Hyperbola

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {x y : X} {d t : ℝ} {q : X × ℝ} (N : Normal n f x)

def sides : Set X := N.e.source ∩ N.e ⁻¹' (width ⁻¹' Ioi 0)

lemma sides_open : IsOpen N.sides :=
  N.e.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage N.e.open_source
    (isOpen_Ioi.preimage width_smooth.continuous)

def localSlide (q : X × ℝ) := slide (N.e q.1) q.2

def move (q : X × ℝ) := N.e.symm (N.localSlide q)

def admissible : Set (X × ℝ) := Prod.fst ⁻¹' N.sides ∩ N.localSlide ⁻¹' N.e.target

lemma localSlide_smooth (hq : q.1 ∈ N.sides) :
    ContMDiffAt (timeModel n) 𝓘(ℝ,ModelSpace n N.index) ∞ N.localSlide q := by
  have hs := N.e.contMDiffOn_toFun.contMDiffAt (N.e.open_source.mem_nhds hq.1)
  have hw : 0 < width (N.e q.1) := hq.2
  exact (slide_smooth (q := (N.e q.1,q.2)) hw).contMDiffAt.comp q
    ((hs.comp q contMDiffAt_fst).prodMk_space contMDiffAt_snd)

lemma admissible_open : IsOpen N.admissible := by
  apply ContinuousOn.isOpen_inter_preimage _ (N.sides_open.preimage continuous_fst)
    N.e.open_target
  exact fun _ h => (N.localSlide_smooth h).continuousAt.continuousWithinAt

lemma move_smooth (hq : q ∈ N.admissible) :
    ContMDiffAt (timeModel n) (𝓡 n) ∞ N.move q :=
  (N.e.symm.contMDiffOn_toFun.contMDiffAt (N.e.open_target.mem_nhds hq.2)).comp q
    (N.localSlide_smooth hq.1)

lemma move_source (hq : q ∈ N.admissible) : N.move q ∈ N.e.source := N.e.map_target hq.2

lemma move_map (hq : q ∈ N.admissible) : N.e (N.move q) = N.localSlide q := N.e.right_inv hq.2

lemma move_height (hq : q ∈ N.admissible) : f (N.move q) = f q.1 + q.2 := by
  rw [move,N.inv_height hq.2,localSlide,slide_height hq.1.2,N.chart_height hq.1.1]
  ring

lemma move_width (hq : q ∈ N.admissible) : width (N.e (N.move q)) = width (N.e q.1) := by
  rw [N.move_map hq,localSlide,slide_width hq.1.2]

lemma move_add (hq : q ∈ N.admissible) (s : ℝ) : N.move (N.move q,s) = N.move (q.1,q.2+s) := by
  change N.e.symm (slide (N.e (N.move q)) s) = _
  rw [N.move_map hq,localSlide,slide_add hq.1.2]
  rfl

lemma zero_admissible (hy : y ∈ N.sides) : (y,0) ∈ N.admissible := by
  refine ⟨hy,?_⟩
  change slide (N.e y) 0 ∈ N.e.target
  rw [slide_zero hy.2]
  exact N.e.map_source hy.1

lemma zero_move (hy : y ∈ N.sides) : N.move (y,0) = y := by
  change N.e.symm (slide (N.e y) 0) = y
  rw [slide_zero hy.2]
  exact N.e.left_inv hy.1

def localShift : LocalShift n f N.sides where
  go := N.move
  center _ h := N.zero_move h
  smooth _ h := (N.admissible_open.eventually_mem (N.zero_admissible h)).mono
    fun _ hz => N.move_smooth hz
  change _ h := (N.admissible_open.eventually_mem (N.zero_admissible h)).mono
    fun _ hz => N.move_height hz

lemma move_preserves (hy : y ∈ N.sides) (d : ℝ) : Preserves (N.exterior d) N.move (y,0) := by
  filter_upwards [N.admissible_open.eventually_mem (N.zero_admissible hy)] with z hz
  rw [N.exterior_iff (N.move_source hz),N.exterior_iff hz.1.1,N.move_width hz]

abbrev wall (d : ℝ) := band f (frontier (N.exterior d)) (f x-d) (f x+d)

variable [T2Space X]

lemma wall_side (hf : Continuous f) (hd : N.Fits d) (hy : y ∈ N.wall d) :
    y ∈ N.sides := by
  have hs := N.wall_source hf hd hy
  exact ⟨hs,show 0 < width (N.e y) by rw [N.width_of_frontier hy.1 hs]; exact sq_pos_of_pos hd.1⟩

lemma wall_admissible (hf : Continuous f) (hd : N.Fits d) (hy : y ∈ N.wall d)
    (ht : f y + t ∈ Icc (f x-d) (f x+d)) : (y,t) ∈ N.admissible := by
  have hs := N.wall_side hf hd hy
  refine ⟨hs,hd.2 ⟨?_,?_⟩⟩
  · change |height (slide (N.e y) t)| ≤ 2*d
    rw [slide_height hs.2,N.chart_height hs.1,abs_le]
    constructor <;> linarith [ht.1,ht.2,hd.1]
  · change width (slide (N.e y) t) ≤ d^2
    rw [slide_width hs.2,N.width_of_frontier hy.1 hs.1]

def wallModel (hf : Continuous f) (hd : N.Fits d) :
    WallModel n f (N.exterior d) (f x-d) (f x+d) where
  U := N.sides
  open_set := N.sides_open
  covers _ h := N.wall_side hf hd h
  lift := N.localShift
  preserves _ h := N.move_preserves (N.wall_side hf hd h) d
  stays y hy t ht := by
    have hm := N.wall_admissible hf hd hy ht
    refine ⟨N.frontier_of_width hd.1 (N.move_source hm) ?_,?_⟩
    · change width (N.e (N.move (y,t))) = d^2
      rw [N.move_width hm,N.width_of_frontier hy.1 hm.1.1]
    · change f (N.move (y,t)) ∈ Icc (f x-d) (f x+d)
      rwa [N.move_height hm]
  add y hy t ht s _ := by
    have hm := N.wall_admissible hf hd hy ht
    filter_upwards [(N.admissible_open.preimage continuous_fst).eventually_mem
      (show ((y,t),s) ∈ Prod.fst ⁻¹' N.admissible from hm)] with q hq
    exact N.move_add hq _

end TwoLink.External.Morse.Normal
