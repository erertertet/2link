module

public import TwoLink.External.EngulfCell
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A cutoff for pushing a compact family of parallel segments

A segment needs to move only if some point lies outside the old cell.
The set of such segments is compact, and by hypothesis none meets the
protected set. A single smooth cutoff is one on these segments and
vanishes on the protected set, at infinity and below the base plane.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Push

open Set Metric Function Topology
open scoped ContDiff

variable {U B F : Set (E 5)} (v : E 5)

def point (p : E 5 × ℝ) : E 5 := p.1 + p.2 • v

theorem continuous_point : Continuous (point v) :=
  continuous_fst.add (continuous_snd.smul continuous_const)

def missing (U B : Set (E 5)) :=
  {x ∈ B | ∃ t ∈ Icc (0:ℝ) 1, x + t • v ∉ U}

theorem compact_missing (hB : IsCompact B) (ho : IsOpen U) :
    IsCompact (missing v U B) := by
  have he : missing v U B =
      Prod.fst '' ((B ×ˢ Icc (0:ℝ) 1) ∩ (point v ⁻¹' U)ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx,t,ht,h⟩
      exact ⟨(x,t),⟨⟨hx,ht⟩,h⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨⟨hx,ht⟩,h⟩,rfl⟩
      exact ⟨hx,t,ht,h⟩
  rw [he]
  exact ((hB.prod isCompact_Icc).inter_right
    (ho.preimage (continuous_point v)).isClosed_compl).image continuous_fst

theorem below (hB : IsCompact B) (ho : IsOpen U) (h : B ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ B, ∀ t ∈ Icc (-(2*ε)) 0, x + t • v ∈ U := by
  have hs : B ×ˢ ({0} : Set ℝ) ⊆ point v ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    change x + t • v ∈ U
    rw [ht,zero_smul,add_zero]
    exact h hx
  obtain ⟨_,W,_,hw,hb,h0,ht⟩ := generalized_tube_lemma hB isCompact_singleton
    (ho.preimage (continuous_point v)) hs
  obtain ⟨r,hr,hrw⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h0 (mem_singleton _)))
  refine ⟨r/3,by positivity,fun x hx t htv => ht (a := (x,t)) ⟨hb hx,hrw ?_⟩⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos htv.2]
  linarith [htv.1]

structure Cut (v : E 5) (U B F : Set (E 5)) where
  ε : ℝ
  pos : 0 < ε
  below : ∀ x ∈ B, ∀ t ∈ Icc (-(2*ε)) 0, x + t • v ∈ U
  b : E 5 → ℝ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  bounds : ∀ z, b z ∈ Icc 0 1
  one : ∀ x ∈ missing v U B, ∀ t ∈ Icc (0:ℝ) 1, b (x + t • v) = 1
  stop : ∀ x ∈ B, ∀ t : ℝ, t ≤ -ε → b (x + t • v) = 0
  fixed : ∀ x ∈ F, b x = 0

theorem exists_cut (s : E 5 →L[ℝ] ℝ) (hv : s v = 1)
    (hB : IsCompact B) (hb : ∀ x ∈ B, s x = 0)
    (ho : IsOpen U) (h : B ⊆ U) (hf : IsClosed F)
    (avoid : ∀ x ∈ missing v U B, ∀ t ∈ Icc (0:ℝ) 1, x + t • v ∉ F) :
    Nonempty (Cut v U B F) := by
  obtain ⟨ε,hε,he⟩ := below v hB ho h
  let T := point v '' (missing v U B ×ˢ Icc (0:ℝ) 1)
  have hT : IsCompact T :=
    ((compact_missing v hB ho).prod isCompact_Icc).image (continuous_point v)
  obtain ⟨R,hR⟩ := hT.isBounded.subset_ball 0
  let S := ball (0:E 5) R ∩ Fᶜ ∩ {z | -ε < s z}
  have hs : IsOpen S :=
    (isOpen_ball.inter hf.isOpen_compl).inter (isOpen_lt continuous_const s.continuous)
  have ht (x) (hx : x ∈ B) (t : ℝ) : s (x + t • v) = t := by
    rw [map_add,hb x hx,map_smul,hv,smul_eq_mul,mul_one,zero_add]
  have sub : T ⊆ S := by
    rintro z hz
    refine ⟨⟨hR hz,?_⟩,?_⟩
    · obtain ⟨⟨x,t⟩,⟨hx,ht'⟩,rfl⟩ := hz
      exact avoid x hx t ht'
    · obtain ⟨⟨x,t⟩,⟨hx,ht'⟩,rfl⟩ := hz
      change -ε < s (x + t • v)
      rw [ht _ hx.1]
      exact (neg_lt_zero.mpr hε).trans_le ht'.1
  obtain ⟨b,hsm,hb',hsup,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hs hT.isClosed sub
  have hn {z} (hz : z ∉ S) : b z = 0 := notMem_support.mp (hsup.symm ▸ hz)
  refine ⟨⟨ε,hε,he,b,hsm,HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) ?_,fun z => hb' (mem_range_self z),?_,?_,?_⟩⟩
  · rw [hsup]
    exact fun _ hz => ball_subset_closedBall hz.1.1
  · exact fun x hx t ht' => (h1 _).mp ⟨(x,t),⟨hx,ht'⟩,rfl⟩
  · exact fun x hx t ht' => hn fun hz => ht'.not_gt ((ht x hx t) ▸ hz.2)
  · exact fun x hx => hn fun hz => hz.1.2 hx

end TwoLink.External.Engulf.Push
