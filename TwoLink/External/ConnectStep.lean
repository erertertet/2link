module

public import TwoLink.External.ConnectRestore
public import TwoLink.External.ConnectCount

/-!
# Strict decrease of the number of components

Restore the fixed collar and compare levels using the inverse
dilation. The affected level loses at least one component. For
every other level the same dilation is a homeomorphism.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped BigOperators
open Set Function Metric Filter MeridianAttach Modification

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}

def count (M : Trace L) := ∑ j, Nat.card (M.Pieces j)

namespace Ends.Arc.Tube.Change

variable {A : M.Ends i} {B : A.Arc} {T : B.Tube} (D : T.Change) (h : M.Marked)

def next : Trace L := D.modification.restore h

lemma next_marked : (D.next h).Marked := D.modification.restore_marked h

lemma next_fibre (j : Fin m) (w : E 5) :
    stretch.symm w ∈ ((D.next h).P j).locus ↔ D.f w = MeridianAttach.center M.a j := by
  change stretch (stretch.symm w) ∈ (D.modification.level j).locus ↔ _
  rw [stretch.apply_symm_apply,D.modification.level_fibre]
  rfl

lemma drop :
    Nat.card ((D.next h).Pieces i) < Nat.card (M.Pieces i) := by
  let S := (M.P i).locus
  let U := ((D.next h).P i).locus
  let e := stretch.symm.toHomeomorph
  have he (x : E 5) : e x ∈ U ↔ D.f x = MeridianAttach.center M.a i := D.next_fibre h i x
  have hk : T.block ∩ e ⁻¹' U = T.block ∩ D.f ⁻¹' {MeridianAttach.center M.a i} := by
    rw [show e ⁻¹' U = D.f ⁻¹' {MeridianAttach.center M.a i} from Set.ext he]
  have hb : IsPathConnected (T.block ∩ e ⁻¹' U) := by rw [hk];exact D.block_connected
  have : Finite (ZerothHomotopy S) := M.pieces_finite i
  have : LocallyPathConnectedSpace U :=
    (show LocallyPathConnectedSpace ((D.next h).P i).Space from
      ChartedSpace.locallyPathConnectedSpace (E 3) _)
  exact Connect.drop (S := S) (U := U) e T.block_compact.isClosed
    (fun x hx => (he x).trans (D.outside_iff hx i)) hb A.x A.y T.block_left T.block_right A.apart

lemma other_le {j : Fin m} (hj : j ≠ i) :
    Nat.card ((D.next h).Pieces j) ≤ Nat.card (M.Pieces j) := by
  have : Finite (M.Pieces j) := M.pieces_finite j
  let e : (M.P j).Space ≃ₜ ((D.next h).P j).Space :=
    stretch.symm.toHomeomorph.subtype (fun w => ((D.next_fibre h j w).trans (D.other hj w)).symm)
  exact Connect.card_le_of_map e.continuous e.surjective

theorem decreases : (D.next h).count < M.count := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j
      exact (D.drop h).le
    exact D.other_le h hj
  exact ⟨i,Finset.mem_univ _,D.drop h⟩

end Ends.Arc.Tube.Change

theorem step (h : M.Marked) (hi : ¬PathConnectedSpace (M.part i)) :
    ∃ N : Trace L, N.Marked ∧ N.T = M.T ∧ N.count < M.count := by
  obtain ⟨A⟩ := M.ends i hi
  obtain ⟨B⟩ := A.arc h
  obtain ⟨T⟩ := B.tube
  obtain ⟨D⟩ := T.change
  exact ⟨D.next h,D.next_marked h,rfl,D.decreases h⟩

end TwoLink.External.Meridian.Trace
