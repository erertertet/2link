module

public import TwoLink.External.ConnectClip
public import TwoLink.External.FibreInitial

/-!
# Finiteness and representatives of the path components of a trace

The compact part of the level and its completion have the same path
components. All components admit representatives in the smaller
closed ball of radius four fifths.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped Topology
open Set Function Filter Metric SurgerySpace

variable {m : ℕ} {L : TwoLink m} (M : Trace L) (i : Fin m)

abbrev Pieces := ZerothHomotopy (M.P i).Space

def piece (x : (M.P i).Space) : M.Pieces i := ZerothHomotopy.mk x

lemma piece_eq {x y : (M.P i).Space} : M.piece i x = M.piece i y ↔ Joined x y :=
  ⟨fun h => Quotient.exact h,fun h => ZerothHomotopy.sound h.somePath⟩

lemma trim_piece {r : ℝ} (hr : 3/4 < r) (x : (M.P i).Space) :
    M.piece i (M.trim i hr x) = M.piece i x := (M.piece_eq i).mpr (M.trim_joined i hr x)

lemma representative (k : M.Pieces i) :
    ∃ x : (M.P i).Space, M.piece i x = k ∧ ‖x.val‖ ≤ 4/5 := by
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective k
  have h : (3:ℝ)/4 < 4/5 := by norm_num
  exact ⟨M.trim i h x,M.trim_piece i h x,M.trim_le i h x⟩

lemma piece_image : M.piece i '' M.part i = univ := by
  apply eq_univ_of_forall
  intro k
  obtain ⟨x,hx,hr⟩ := M.representative i k
  exact ⟨x,hr.trans (by norm_num : (4:ℝ)/5 ≤ 1),hx⟩

theorem pieces_finite : Finite (M.Pieces i) := by
  have : LocallyPathConnectedSpace (M.P i).Space :=
    ChartedSpace.locallyPathConnectedSpace (E 3) _
  have hc : Continuous (M.piece i) := ZerothHomotopy.isQuotientMap_mk.continuous
  have hk := (M.part_compact i).image hc
  rw [M.piece_image] at hk
  have : CompactSpace (M.Pieces i) := isCompact_univ_iff.mp hk
  exact finite_of_compact_of_discrete

def retractPart : C((M.P i).Space,M.part i) :=
  ⟨_,(M.trim_continuous i (by norm_num : (3:ℝ)/4 < 1)).subtype_mk (fun x => M.trim_le i _ x)⟩

lemma retractPart_fixed (x : M.part i) : M.retractPart i x.val = x :=
  Subtype.ext (M.trim_fixed i (by norm_num : (3:ℝ)/4 < 1) x.val x.property)

theorem part_joined (x y : M.part i) :
    Joined x y ↔ Joined x.val y.val := by
  constructor
  · exact fun h => h.map continuous_subtypeVal
  intro h
  have ht := h.map (M.retractPart i).continuous
  rwa [M.retractPart_fixed,M.retractPart_fixed] at ht

lemma part_nonempty : Nonempty (M.part i) :=
  ⟨M.retractPart i (M.level_nonempty i).some⟩

theorem part_connected_iff :
    PathConnectedSpace (M.part i) ↔ PathConnectedSpace (M.P i).Space := by
  constructor
  · intro hc
    refine ⟨M.level_nonempty i,fun x y => ?_⟩
    have h := (M.part_joined i _ _).mp (hc.joined (M.retractPart i x) (M.retractPart i y))
    have hr : (3:ℝ)/4 < 1 := by norm_num
    exact (M.trim_joined i hr x).symm.trans (h.trans (M.trim_joined i hr y))
  exact fun hc => ⟨M.part_nonempty i,fun x y => (M.part_joined i _ _).mpr (hc.joined _ _)⟩

theorem part_connected_iff_subsingleton :
    PathConnectedSpace (M.part i) ↔ Subsingleton (M.Pieces i) := by
  have := M.level_nonempty i
  rw [M.part_connected_iff,pathConnectedSpace_iff_zerothHomotopy]
  exact and_iff_right inferInstance

theorem split_points (h : ¬ PathConnectedSpace (M.part i)) :
    ∃ x y : (M.P i).Space, ‖x.val‖ ≤ 4/5 ∧ ‖y.val‖ ≤ 4/5 ∧ ¬Joined x y := by
  have hn : ¬Subsingleton (M.Pieces i) := fun hs => h ((M.part_connected_iff_subsingleton i).mpr hs)
  have : Nontrivial (M.Pieces i) := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨j,k,hjk⟩ := exists_pair_ne (M.Pieces i)
  obtain ⟨x,hx,hr⟩ := M.representative i j
  obtain ⟨y,hy,hs⟩ := M.representative i k
  exact ⟨x,y,hr,hs,fun h => hjk (hx.symm.trans (((M.piece_eq i).mpr h).trans hy))⟩

end TwoLink.External.Meridian.Trace
