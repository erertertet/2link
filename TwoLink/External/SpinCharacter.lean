module

public import TwoLink.External.SpinContinuous
public import TwoLink.External.SpinTraverse
public import Mathlib.Data.ZMod.Basic

/-!
# The parity character for frames

A chosen frame makes composition of two loops into a based product.
The based product is homotopic to concatenation. As a result we obtain
a faithful character of the fundamental group with values in ℤ/2 and
a formula for the parity of the concatenation of any two loops.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Function FrameTube FundamentalGroup
open scoped ContDiff Manifold unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass

variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def multiply (x : Frames A F) : C(Frames A F × Frames A F,Frames A F) :=
  compose.comp ((ContinuousMap.fst).prodMk
    (compose.comp ((ContinuousMap.const _ (⟨x.val.inverse,x.property.inverse⟩ : Frames F A)).prodMk
      (ContinuousMap.snd))))

lemma multiply_left (x z : Frames A F) : multiply x (x,z) = z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact fun _ => (x.property.inverse_apply_eq.mp rfl).symm

lemma multiply_right (x z : Frames A F) : multiply x (z,x) = z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  exact fun _ => congrArg z.val (x.property.inverse_apply_eq.mpr rfl)

variable {x : Frames A F}

def pathProduct (p q : Path x x) : Path x x :=
  ((p.prod q).map (multiply x).continuous).cast
    (multiply_left x x).symm (multiply_left x x).symm

theorem pathProduct_homotopic (p q : Path x x) :
    (p.trans q).Homotopic (pathProduct p q) := by
  have h : ((p.prod (Path.refl x)).trans ((Path.refl x).prod q)).Homotopic (p.prod q) := by
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl p) (Path.Homotopy.reflTrans q)⟩
  have he := (h.map (multiply x)).pathCast (multiply_left x x).symm (multiply_left x x).symm
  apply Path.Homotopic.trans _ he
  apply Path.Homotopic.Quotient.eq.mp
  congr 1
  apply Path.ext
  funext t
  change p.trans q t = multiply x (((p.prod (Path.refl x)).trans ((Path.refl x).prod q)) t)
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact (multiply_right _ _).symm
  · exact (multiply_left _ _).symm

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ F]

theorem pathProduct_bounds (hd : 3 ≤ Module.finrank ℝ A) (p q : Path x x) :
    Bounds (free (pathProduct p q)) ↔ (Bounds (free p) ↔ Bounds (free q)) := by
  let c := ContinuousMap.const (Sphere 1) (⟨x.val.inverse,x.property.inverse⟩ : Frames F A)
  have h : Bounds c := ⟨_,ContinuousMap.Homotopic.refl _⟩
  have he : free (pathProduct p q) = composeLoops (free p) (composeLoops c (free q)) := by
    apply ContinuousMap.ext
    intro y
    obtain ⟨t,rfl⟩ := around_surjective y
    rw [free_around]
    change _ = multiply x (free p (around t),free q (around t))
    rw [free_around,free_around]
    rfl
  have hf : 3 ≤ Module.finrank ℝ F := by
    obtain ⟨e,_⟩ := x.property
    exact hd.trans_eq e.toLinearEquiv.finrank_eq
  rw [he,compose_iff hd,compose_iff hf]
  simp only [h,true_iff]

theorem trans_null (hd : 3 ≤ Module.finrank ℝ A) (p q : Path x x) :
    (p.trans q).Homotopic (Path.refl x) ↔
      (p.Homotopic (Path.refl x) ↔ q.Homotopic (Path.refl x)) := by
  have h := pathProduct_bounds hd p q
  unfold Bounds at h
  rw [free_null,free_null,free_null] at h
  exact Iff.trans ⟨(pathProduct_homotopic p q).symm.trans,(pathProduct_homotopic p q).trans⟩ h

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F] in
lemma class_eq_one (p : Path x x) :
    fromPath (pathClass p) = 1 ↔ p.Homotopic (Path.refl x) :=
  ⟨fun h => Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h),
    fun h => congrArg fromPath (Path.Homotopic.Quotient.eq.mpr h)⟩

theorem mul_eq_one_iff (hd : 3 ≤ Module.finrank ℝ A)
    (a b : FundamentalGroup (Frames A F) x) : a*b = 1 ↔ (a = 1 ↔ b = 1) := by
  rcases a with ⟨⟨p⟩⟩
  rcases b with ⟨⟨q⟩⟩
  change fromPath (pathClass (q.trans p)) = 1 ↔
    (fromPath (pathClass p) = 1 ↔ fromPath (pathClass q) = 1)
  rw [class_eq_one,class_eq_one,class_eq_one,
    trans_null hd]
  exact iff_comm

open Classical in
def character (hd : 3 ≤ Module.finrank ℝ A) (x : Frames A F) :
    FundamentalGroup (Frames A F) x →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd (if a = 1 then 0 else 1)
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 1
    · simp [ha]
    by_cases hb : b = 1
    · simp [hb]
    have he : a*b = 1 := (mul_eq_one_iff hd _ _).mpr (by simp [ha,hb])
    rw [ite_eq_left he,ite_eq_right ha,ite_eq_right hb]
    decide

lemma character_eq_one (hd : 3 ≤ Module.finrank ℝ A)
    (a : FundamentalGroup (Frames A F) x) : character hd x a = 1 ↔ a = 1 := by
  by_cases ha : a = 1
  · simp [ha]
  rw [iff_false_intro ha,iff_false]
  classical
  change Multiplicative.ofAdd (if a = 1 then (0 : ZMod 2) else 1) ≠ 1
  rw [ite_eq_right ha]
  decide

theorem character_injective (hd : 3 ≤ Module.finrank ℝ A) (x : Frames A F) :
    Injective (character hd x) := by
  rw [injective_iff_map_eq_one]
  exact fun a => (character_eq_one hd a).mp

theorem extends_iff_character (hd : 3 ≤ Module.finrank ℝ A)
    (g : C(Sphere 1,Frames A F)) (hg : Smooth (fun x => (g x).val)) :
    Extends (fun x => (g x).val) ↔
      character hd (g start) (fromPath (pathClass (traverse g))) = 1 := by
  rw [bounds_iff hg,character_eq_one]
  exact (traverse_null g).trans (class_eq_one _).symm

end TwoLink.External.Spin
