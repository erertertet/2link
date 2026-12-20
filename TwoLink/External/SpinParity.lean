module

public import TwoLink.External.SpinPeriod

/-!
# Parity under transport, concatenation and composition

The period can be evaluated on a parameterized frame loop or pulled
back through a continuous family of frames. Summing two loops can be
recorded either by paths joined with an arc, or by the corresponding
relation in integral homology up to twice any class.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open FrameTube

lemma add_zero_iff (a b : ZMod 2) : a+b = 0 ↔ (a = 0 ↔ b = 0) := by
  decide +revert

lemma two_zero (a : ZMod 2) : (2 : ℕ) • a = 0 := by decide +revert

private lemma eq_of_zero_iff (a b : ZMod 2) (h : a = 0 ↔ b = 0) : a = b := by
  decide +revert

variable {A D F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ D]
  (hd : 3 ≤ Module.finrank ℝ A)

def parity (f : C(Sphere 1,Frames A F)) : ZMod 2 := period hd (Ambient.push 1 f aroundClass)

lemma parity_traverse (f : C(Sphere 1,Frames A F)) :
    parity hd f = weight hd (traverse f) := period_eq hd f

theorem parity_zero (f : C(Sphere 1,Frames A F)) :
    parity hd f = 0 ↔ Bounds f := (bounds_iff_period hd f).symm

theorem parity_zero_iff (f : C(Sphere 1,Frames A F)) (hf : Smooth (fun x => (f x).val)) :
    parity hd f = 0 ↔ Extends (fun x => (f x).val) := (extends_iff_period hd f hf).symm

theorem parity_homotopy {f g : C(Sphere 1,Frames A F)} (h : f.Homotopic g) :
    parity hd f = parity hd g := by
  obtain ⟨H⟩ := h
  rw [parity,Ambient.push_homotopy _ H]
  rfl

theorem parity_compose (hD : 3 ≤ Module.finrank ℝ D)
    (f : C(Sphere 1,Frames D F)) (g : C(Sphere 1,Frames A D)) :
    parity hd (composeLoops f g) = parity hD f + parity hd g := by
  apply eq_of_zero_iff
  rw [add_zero_iff,parity_zero,parity_zero,parity_zero,compose_iff hD]

variable {x y : Frames A F}

lemma parity_free (p : Path x x) : parity hd (free p) = weight hd p := by
  apply eq_of_zero_iff
  rw [parity_zero,weight_loop]
  exact free_null p

lemma weight_backtrack (p : Path x y) : weight hd p.symm + weight hd p = 0 := by
  have h : (p.trans p.symm).Homotopic (Path.refl x) := by
    apply Path.Homotopic.Quotient.eq.mp
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.mk_refl]
  rw [← weight_add hd h,weight_loop]

lemma weight_trans {z : Frames A F} (p : Path x y) (q : Path y z) :
    weight hd (p.trans q) = weight hd q + weight hd p :=
  weight_add hd (Path.Homotopic.refl _)

theorem parity_connected_sum (f g h : C(Sphere 1,Frames A F)) (p : Path (f start) (g start))
    (hs : h.Homotopic (free (((traverse f).trans p).trans ((traverse g).trans p.symm)))) :
    parity hd h = parity hd f + parity hd g := by
  rw [parity_homotopy hd hs,parity_free,weight_trans,weight_trans,weight_trans,
    parity_traverse,parity_traverse]
  calc
    _ = weight hd p.symm + weight hd p + (weight hd (traverse f) + weight hd (traverse g)) := by
      abel
    _ = _ := by rw [weight_backtrack,zero_add]

variable {X : Type} [TopologicalSpace X] (L : C(X,Frames A F))

theorem parity_homologous {f g : C(Sphere 1,X)} {z : Ambient.H 1 X}
    (h : Ambient.push 1 f aroundClass = Ambient.push 1 g aroundClass + (2:ℕ) • z) :
    parity hd (L.comp f) = parity hd (L.comp g) := by
  rw [parity,parity,Ambient.push_comp,Ambient.push_comp,h,map_add,map_add,
    map_nsmul,map_nsmul,two_zero,add_zero]

theorem parity_sum {f g h : C(Sphere 1,X)} {z : Ambient.H 1 X}
    (hs : Ambient.push 1 h aroundClass = Ambient.push 1 f aroundClass +
      Ambient.push 1 g aroundClass + (2:ℕ) • z) :
    parity hd (L.comp h) = parity hd (L.comp f) + parity hd (L.comp g) := by
  simp only [parity,Ambient.push_comp,hs,map_add,map_nsmul,two_zero,add_zero]

end TwoLink.External.Spin
