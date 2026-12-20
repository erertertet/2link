module

public import TwoLink.External.EngulfBall
public import TwoLink.External.EngulfPlate
import TwoLink.External.EngulfPush

/-!
# Engulfing one further point

The union of cells containing a given compact set is open. It is closed
as well, since a point in its closure outside the compact set has a cell
neighborhood in which a short push does not disturb the set.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Function Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  [T2Space X] [IsManifold (𝓡 5) ∞ X] [PreconnectedSpace X]

lemma Sweep.measure {p : ℕ} {v : E p} (hv : v ≠ 0) :
    ∃ s : E p →L[ℝ] ℝ, s v = 1 := by
  have : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (PiLp.ext hn)
  obtain ⟨i,hi⟩ := this
  refine ⟨(v i)⁻¹ • (EuclideanSpace.proj i : E p →L[ℝ] ℝ),?_⟩
  exact inv_mul_cancel₀ hi

theorem add_point_compact {K : Set X} (hK : IsCompact K) (A : Cell X)
    (hA : K ⊆ range A.map) (x : X) :
    ∃ C : Cell X, K ⊆ range C.map ∧ x ∈ range C.map := by
  let S := {y : X | ∃ C : Cell X, K ⊆ range C.map ∧ y ∈ range C.map}
  have ho : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨C,hc,hy⟩
    exact ⟨_,fun _ h => ⟨C,hc,h⟩,C.open_range,hy⟩
  have hc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro z hz
    by_cases hk : z ∈ K
    · exact ⟨A,hA,hA hk⟩
    obtain ⟨e,he,hr⟩ := exists_cell_in (x := z) (hK.isClosed.isOpen_compl.mem_nhds hk)
    obtain ⟨_,⟨v,rfl⟩,C,hc,hy⟩ := (_root_.mem_closure_iff.mp hz) _ e.open_range ⟨0,he⟩
    by_cases hv : v = 0
    · subst v
      exact ⟨C,hc,he ▸ hy⟩
    obtain ⟨s,hs⟩ := Sweep.measure (neg_ne_zero.mpr hv)
    let c := e.center v
    have hc₀ : c.map 0 ∈ range C.map := by rwa [e.center_zero]
    have hr' : range c.map ⊆ Kᶜ := by rwa [e.center_range]
    obtain ⟨D,hd,hm⟩ := push c C (-v) s hs (B := {0}) isCompact_singleton
      (by simp) hK hc (by simpa) (fun _ _ _ _ h => (hr' (mem_range_self _) h).elim)
    refine ⟨D,hd,?_⟩
    have ht := hm 0 rfl 1 ⟨zero_le_one,le_rfl⟩
    change e.map (v + (1 : ℝ) • (0 + (1 : ℝ) • -v)) ∈ range D.map at ht
    simpa [he] using ht
  have h : S = univ := (show IsClopen S from ⟨hc,ho⟩).eq_univ
    ⟨_,A,hA,mem_range_self 0⟩
  show x ∈ S
  rw [h]
  exact mem_univ _

theorem add_point : AddPoint X := by
  intro K hK A hA x
  obtain ⟨C,hc,hx⟩ := add_point_compact hK.compact A hA x
  exact ⟨C,union_subset hc (singleton_subset_iff.mpr hx)⟩

end TwoLink.External.Engulf
