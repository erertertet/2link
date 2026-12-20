module

public import TwoLink.External.CrossTable
public import TwoLink.External.DiagAlternating
public import TwoLink.External.SingularLocalExcision

/-!
# Relative homotopy invariance for the diagonal class

The ordinary product with an interval has multiplicity one. Its
boundary formula gives invariance on a chain if the entire homotopy
misses the diagonal on the boundary.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Cross

open Op Set Convexity Product Local External.Diag
open scoped unitInterval

def p14 : WithBoundary (col 4) p13.op (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,d_col,p13.rule]
    simp [d_d])

def p15 : WithBoundary (col 5) p14.op (-1) :=
  fill _ _ _ (by
    rw [prescribed,map_add,map_zsmul,d_col,p14.rule]
    simp [d_d])

def interval : Simplex 1 I := StdSimplex.homeomorphI.toContinuousMap

lemma face_last : face interval 0 (center 0) = 1 := by
  rw [face_apply,show center 0 = StdSimplex.single 0 from Subsingleton.elim _ _,incl_single]
  exact StdSimplex.homeomorphI_single_one

lemma face_first : face interval 1 (center 0) = 0 := by
  rw [face_apply,show center 0 = StdSimplex.single 0 from Subsingleton.elim _ _,incl_single]
  exact StdSimplex.homeomorphI_single_zero

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma ends (a : Chain n X) :
    (col n).mul (d 0 (single interval)) a =
      push n (vertical (1:I)) a - push n (vertical (0:I)) a := by
  rw [d_edge,Op.sub_left,col_mul,col_mul,face_last,face_first]

theorem slide {f : Weight 5 (Y × Y)} (hf : IsThom f)
    (H : C(I × X,Y × Y)) {K : Set X} {z : Chain 5 X} (hz : z ∈ Cyc 5 K)
    (ha : ∀ t x, x ∉ K → H (t,x) ∈ off Y) :
    f (push 5 (H.comp (vertical (0:I))) z) = f (push 5 (H.comp (vertical (1:I))) z) := by
  have e := hf.boundary (push 6 H (p15.op.mul (single interval) z))
  rw [d_push,p15.rule,neg_one_smul,ends,map_add,map_neg,map_sub,← push_comp,← push_comp,
    map_add,map_sub,map_neg] at e
  have h : Inside (off Y) (push 5 H (p14.op.mul (single interval) (d 4 z))) :=
    inside_map H (U := univ ×ˢ Kᶜ) (fun p hp => ha p.1 p.2 hp.2)
      (p14.op.inside (whole _) (mem_relative.mp hz))
  rw [hf.away h,neg_zero,add_zero,sub_eq_zero] at e
  exact e.symm

theorem vertical_zero_iff [T2Space Y] [ChartedSpace Model Y]
    {f : Weight 5 (Y × Y)} (hf : IsThom f) (p : Y) {z : Chain 5 Y} (hz : z ∈ Cyc 5 {p}) :
    f (push 5 (vertical p) z) = 0 ↔ z ∈ Bdy 5 {p} := by
  have kill (v : Chain 5 Y) (hv : v ∈ Bdy 5 {p}) : f (push 5 (vertical p) v) = 0 := by
    have he : (vertical p (Y := Y)) ⁻¹' diagonal Y = {p} := by
      ext y
      exact eq_comm
    apply hf.valid
    exact bdy_push (vertical p) (K := diagonal Y) (by rw [he]; exact hv)
  refine ⟨fun h => ?_,kill z⟩
  obtain ⟨c,hc⟩ := Chart.covers p
  obtain ⟨v,hv,hv',he⟩ :=
    localize c.isOpen isClosed_singleton (singleton_subset_iff.mpr hc) hz
  have e := kill _ he
  rw [map_sub,map_sub,h,zero_sub,neg_eq_zero] at e
  have hb := (hf.slice_zero_iff c hc ⟨hv,hv'⟩).mp e
  exact sub_add_cancel z v ▸ (Bdy 5 {p}).add_mem he (bounds_mono (subset_univ _) hb)

end TwoLink.Singular.Cross
