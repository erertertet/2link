module

public import TwoLink.External.EngulfMesh
public import TwoLink.External.EngulfThin

/-!
# Bounded pieces of the primal and dual grids are thin
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Metric Function Grid
open scoped ContDiff Manifold

lemma slice_plane (R : ℝ) (s : Triple) (a : s.val → ℝ) :
    Thin (closedBall (0:E 5) R ∩ {x | ∀ i : s.val, x i = a i}) := by
  let K := closedBall (0:E 5) R ∩ {x | ∀ i : s.val, x i = a i}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) i.val).continuous continuous_const
  let e : (s.valᶜ : Finset (Fin 5)) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,Finset.card_compl,s.property]; simp)
  let p : E 5 → E 2 := fun x => WithLp.toLp 2 fun i => x (e.symm i).val
  let q : E 2 → E 5 := fun x =>
    WithLp.toLp 2 fun i => if h : i ∈ s.val then a ⟨i,h⟩
      else x (e ⟨i,Finset.mem_compl.mpr h⟩)
  have hp : Continuous p := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
    rw [contDiff_piLp]
    exact fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e.symm i).val).contDiff
  have hq : ContDiff ℝ ∞ q := by
    rw [contDiff_piLp]
    intro i
    by_cases h : i ∈ s.val
    · simp only [q,dite_eq_left h]
      exact contDiff_const
    · simp only [q,dite_eq_right h]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (e ⟨i,Finset.mem_compl.mpr h⟩)).contDiff
  have he : q '' (p '' K) = K := by
    have hi (x : E 5) (hx : x ∈ K) : q (p x) = x := by
      ext i
      by_cases h : i ∈ s.val
      · simp only [q,dite_eq_left h]
        exact (hx.2 ⟨i,h⟩).symm
      · simp [p,q,h]
    rw [image_image]
    exact image_congr hi |>.trans (image_id K)
  change Thin K
  rw [← he]
  exact Thin.piece q (hK.image hp) (fun _ _ => hq.contDiffAt.contMDiffAt)

lemma lattice_thin (b R : ℝ) : Thin (lattice b ∩ closedBall (0:E 5) R) := by
  let N := ⌈R + |b|⌉
  let J := Icc (-N) N
  have : Finite J := (finite_Icc _ _).to_subtype
  let K := fun (s : Triple) (n : s.val → J) =>
    closedBall (0:E 5) R ∩ {x | ∀ i : s.val, x i = ((n i).val:ℝ) + b}
  have he : lattice b ∩ closedBall (0:E 5) R = ⋃ s : Triple, ⋃ n : s.val → J, K s n := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨s,hs⟩,hx⟩
      have hm (i : s.val) : ∃ n : J, x i = (n.val:ℝ) + b := by
        obtain ⟨n,hn⟩ := hs _ i.property
        have hb : |(n:ℝ)| ≤ N := by
          have he := PiLp.norm_apply_le x i.val
          rw [Real.norm_eq_abs,hn] at he
          rw [mem_closedBall,dist_zero_right] at hx
          apply le_trans _ (Int.le_ceil _)
          calc
            _ = |(n:ℝ) + b - b| := by rw [add_sub_cancel_right]
            _ ≤ _ := (abs_sub _ _).trans (add_le_add_left (he.trans hx) _)
        have hi : |n| ≤ N := by exact_mod_cast hb
        exact ⟨⟨n,abs_le.mp hi⟩,hn⟩
      choose n hn using hm
      exact ⟨s,n,hx,hn⟩
    · rintro ⟨s,n,hx,hn⟩
      exact ⟨⟨s,fun i hi => ⟨_,hn ⟨i,hi⟩⟩⟩,hx⟩
  rw [he]
  exact Thin.iUnion fun s => Thin.iUnion fun n => slice_plane R s (fun i => ((n i).val:ℝ) + b)

namespace Mesh
variable {R : ℝ} (m : Mesh R)

lemma thin_bad : Thin m.bad := (lattice_thin _ _).image (fun _ _ =>
  (show ContDiff ℝ ∞ (fun z : E 5 => m.δ • z) from (contDiff_const (c := m.δ)).smul contDiff_id).contDiffAt.contMDiffAt)

lemma thin_good : Thin m.good := (lattice_thin _ _).image (fun _ _ =>
  (show ContDiff ℝ ∞ (fun z : E 5 => m.δ • z) from (contDiff_const (c := m.δ)).smul contDiff_id).contDiffAt.contMDiffAt)

end Mesh

end TwoLink.External.Engulf
