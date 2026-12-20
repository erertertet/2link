module

public import TwoLink.External.HurScore
public import TwoLink.External.ComplementFinite

/-!
# Labelling singular edges by the fundamental group

The edge from vertex i to j receives the monodromy obtained by closing
it using the two paths from the basepoint. On triangles the product
is taken in the order of Mathlib's fundamental group.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Singular FiniteCover FundamentalGroup
open Path.Homotopic.Quotient renaming mk → pathClass

variable {Y P : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [Group P] {y : Y}
variable (E : FundamentalGroup Y y ≃* P)

def ray (y x : Y) := PathConnectedSpace.somePath y x

def label (e : Simplex 1 Y) : P :=
  E (close (ray y _) (ray y _) (pathClass (along e)))

theorem label_edge {x z : Y} (p : Path x z) :
    label E (edge p) = E (close (ray y x) (ray y z) (pathClass p)) := by
  have h {u v : Y} (hu : u = x) (hv : v = z) :
      E (close (ray y u) (ray y v) (pathClass (p.cast hu hv))) =
        E (close (ray y x) (ray y z) (pathClass p)) := by
    subst u v
    rfl
  have eq : along (edge p) = p.cast (edge_zero p) (edge_one p) := by
    ext t
    exact edge_interval p t
  rw [label,eq]
  apply h

theorem label_mul (σ : Simplex 2 Y) :
    label E (face σ 1) = label E (face σ 0) * label E (face σ 2) := by
  obtain ⟨a,b,c,p,q,r,hp,hq,hr,h⟩ := read σ
  rw [hp,hq,hr,label_edge,label_edge,label_edge,← Path.Homotopic.Quotient.eq.mpr h,
    Path.Homotopic.Quotient.mk_trans,close_trans _ (ray y b) _,map_mul]

def loop (g : P) : Path y y :=
  (Path.Homotopic.Quotient.mk_surjective (E.symm g).toPath).choose

section
omit [PathConnectedSpace Y]
theorem loop_class (g : P) : pathClass (loop E g) = (E.symm g).toPath :=
  (Path.Homotopic.Quotient.mk_surjective (E.symm g).toPath).choose_spec

theorem loop_product (g h : P) :
    ((loop E h).trans (loop E g)).Homotopic (loop E (g * h)) := by
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.mk_trans,loop_class,loop_class,loop_class,map_mul]
  rfl

def standard (g h : P) : Simplex 2 Y := (realize (loop_product E g h)).choose

@[simp] theorem standard₂ (g h : P) : face (standard E g h) 2 = edge (loop E h) :=
  (realize (loop_product E g h)).choose_spec.1

@[simp] theorem standard₀ (g h : P) : face (standard E g h) 0 = edge (loop E g) :=
  (realize (loop_product E g h)).choose_spec.2.1

@[simp] theorem standard₁ (g h : P) : face (standard E g h) 1 = edge (loop E (g*h)) :=
  (realize (loop_product E g h)).choose_spec.2.2

def barScore (g h : P) := score y (standard E g h)

end

theorem barScore_cocycle (g h k : P) : barScore E g h + barScore E (g*h) k =
    barScore E h k + barScore E g (h*k) := by
  have hs := score_boundary (a := standard E g h) (b := standard E g (h*k))
    (c := standard E (g*h) k) (d := standard E h k) y
    (by simp) (by simp) (by simp) (by simp [mul_assoc]) (by simp) (by simp)
  unfold barScore
  rw [← sub_eq_zero]
  convert hs using 1
  abel

def diagonal (y : Y) (e : Simplex 1 Y) :=
  (ray y (e (.single 0))).trans (along e)

theorem label_square (e : Simplex 1 Y) :
    ((loop E (label E e)).trans (ray y (e (.single 1)))).Homotopic (diagonal y e) := by
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.mk_trans,loop_class,label,MulEquiv.symm_apply_apply]
  let t := pathClass (ray y (e (.single 1)))
  change ((pathClass (diagonal y e)).trans t.symm).trans t = _
  rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem edge_square (e : Simplex 1 Y) :
    ∃ A B : Simplex 2 Y, face A 2 = edge (ray y (e (.single 0))) ∧ face A 0 = e ∧
      face A 1 = face B 1 ∧ face B 2 = edge (loop E (label E e)) ∧
      face B 0 = edge (ray y (e (.single 1))) := by
  obtain ⟨A,ha₂,ha₀,ha₁⟩ := realize (p := ray y (e (.single 0))) (q := along e)
    (r := diagonal y e) (.refl _)
  obtain ⟨B,hb₂,hb₀,hb₁⟩ := realize (label_square E e)
  exact ⟨A,B,ha₂,ha₀.trans (edge_along e),ha₁.trans hb₁.symm,hb₂,hb₀⟩

def bottom (e : Simplex 1 Y) := (edge_square E e).choose

def top (e : Simplex 1 Y) := (edge_square E e).choose_spec.choose

theorem square_faces (e : Simplex 1 Y) :
    face (bottom E e) 2 = edge (ray y (e (.single 0))) ∧ face (bottom E e) 0 = e ∧
    face (bottom E e) 1 = face (top E e) 1 ∧ face (top E e) 2 = edge (loop E (label E e)) ∧
    face (top E e) 0 = edge (ray y (e (.single 1))) := (edge_square E e).choose_spec.choose_spec

def correction (e : Simplex 1 Y) := score y (bottom E e) - score y (top E e)

end TwoLink.External.Hur
