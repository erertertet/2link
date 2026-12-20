module

public import TwoLink.External.SpinHomotopy
public import TwoLink.External.SpinCancel

/-!
# Addition of the two extension classes under composition

The key point is to move a turn across an extending loop. Contract the
loop to a constant first. Constant changes of basis preserve extendability,
so a conjugate of a turn is either extendable together with the turn, or
becomes extendable on applying the dichotomy once more. This argument
does not need to distinguish the two classes by an obstruction theorem.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Function FrameTube
open scoped ContDiff Manifold unitInterval

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

abbrev Plus (D : Type) := E 2 × D

theorem sandwich_const (hd : 0 < Module.finrank ℝ D)
    (C : Plus D →L[ℝ] Plus D) (hi : C.IsInvertible) :
    Extends (product (single D) (product (fun _ => C) (single D))) := by
  let c := fun _ : Sphere 1 => C
  have hc : Extends c := ⟨_,contDiff_const,fun _ => hi,fun _ => rfl⟩
  by_cases h : Extends (single D)
  · exact h.join (hc.join h)
  let A := product (inverse c) (product (single D) c)
  have hs : Smooth A := hc.inv.smooth.clm_comp (single_smooth.clm_comp hc.smooth)
  have ha (x) : (A x).IsInvertible :=
    (hc.inv.invertible x).comp ((single_invertible _).comp hi)
  have hn : ¬ Extends A := fun z => h ((hc.right _).mp ((hc.inv.left _).mp z))
  have ht := (dichotomy hd
    (by rw [Module.finrank_prod,finrank_euclideanSpace_fin]) hs ha).resolve_left hn
  rw [twist_eq] at ht
  unfold A at ht
  rw [assoc,assoc] at ht
  exact (hc.inv.left _).mp ht

theorem sandwich (hd : 0 < Module.finrank ℝ D)
    {b : Sphere 1 → Plus D →L[ℝ] Plus D} (hb : Extends b) :
    Extends (product (single D) (product b (single D))) := by
  have hs := single_smooth (D := D)
  have hs' : Smooth (product (single D) (product b (single D))) :=
    hs.clm_comp (hb.smooth.clm_comp hs)
  obtain ⟨B,hB,hBi,he⟩ := hb
  let P (z : I × Sphere 1) := (1-z.1.val) • z.2.val
  have hp : Continuous P :=
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)
  let H (z : I × Sphere 1) := (single D z.2).comp ((B (P z)).comp (single D z.2))
  have ht : Continuous (fun z : I × Sphere 1 => single D z.2) := hs.continuous.comp continuous_snd
  have hH : Continuous H := ht.clm_comp ((hB.continuous.comp hp).clm_comp ht)
  have hi (z) : (H z).IsInvertible :=
    (single_invertible _).comp ((hBi _).comp (single_invertible _))
  have h := sandwich_const hd (B 0) (hBi 0)
  apply (homotopy_of_continuous hs' h.smooth hH hi _ _).mpr h
  · intro x
    simp only [H,P,show (0:I).val = 0 from rfl,sub_zero,one_smul,he,product]
  · intro x
    simp only [H,P,show (1:I).val = 1 from rfl,sub_self,zero_smul,product]

lemma left_turn (hd : 0 < Module.finrank ℝ D)
    {b : Sphere 1 → Plus D →L[ℝ] Plus D} (h : Extends (product b (single D))) :
    Extends (product (single D) b) := by
  apply ((twice_product hd).right _).mp
  rw [assoc,← assoc b]
  exact sandwich hd h

lemma add_same (hd : 0 < Module.finrank ℝ D)
    {a b : Sphere 1 → Plus D →L[ℝ] Plus D}
    (ha : Smooth a) (hai : ∀ x, (a x).IsInvertible)
    (hb : Smooth b) (hbi : ∀ x, (b x).IsInvertible) :
    Extends (product a b) ↔ (Extends a ↔ Extends b) := by
  constructor
  · intro h
    exact ⟨fun ha => (ha.left _).mp h,fun hb => (hb.right _).mp h⟩
  intro he
  by_cases h : Extends a
  · exact h.join (he.mp h)
  have hf : Module.finrank ℝ (Plus D) = 2 + Module.finrank ℝ D := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin]
  have ha' := (dichotomy hd hf ha hai).resolve_left h
  have hb' := (dichotomy hd hf hb hbi).resolve_left (mt he.mpr h)
  rw [twist_eq] at ha' hb'
  have hv := (twice_product hd).inv.join (left_turn hd hb')
  rw [← assoc] at hv
  have heq : product (inverse (product (single D) (single D))) (single D) =
      inverse (single D) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ((twice_product hd).invertible x).inverse_apply_eq.mpr
    exact congrArg (single D x) ((single_invertible x).inverse_apply_eq.mp rfl)
  rw [heq] at hv
  have h' := ha'.join hv
  have heq' : product (product a (single D)) (product (inverse (single D)) b) =
      product a b := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg (a x) ((single_invertible x).inverse_apply_eq.mp rfl).symm
  rwa [heq'] at h'


variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : Sphere 1 → D →L[ℝ] F} {b : Sphere 1 → A →L[ℝ] D}

theorem product_iff (hd : 3 ≤ Module.finrank ℝ D)
    (ha : Smooth a) (hai : ∀ x, (a x).IsInvertible)
    (hb : Smooth b) (hbi : ∀ x, (b x).IsInvertible) :
    Extends (product a b) ↔ (Extends a ↔ Extends b) := by
  let k := Module.finrank ℝ D - 2
  have hk : 0 < Module.finrank ℝ (E k) := by rw [finrank_euclideanSpace_fin]; unfold k; omega
  let e : Plus (E k) ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]; unfold k; omega)
  obtain ⟨j,_⟩ := hai (angle 0)
  obtain ⟨l,_⟩ := hbi (angle 0)
  let f := j.symm.trans e.symm
  let g := e.trans l.symm
  let e₀ := fun _ : Sphere 1 => e.toContinuousLinearMap
  let e₁ := fun _ : Sphere 1 => e.symm.toContinuousLinearMap
  let c := fun _ : Sphere 1 => f.toContinuousLinearMap
  let d := fun _ : Sphere 1 => g.toContinuousLinearMap
  have hc : Extends c := Extends.const _
  have hd' : Extends d := Extends.const _
  have h₀ : Extends e₀ := Extends.const _
  have h₁ : Extends e₁ := Extends.const _
  have := FiniteDimensional.of_injective j.symm.toLinearEquiv.toLinearMap j.symm.injective
  let a' := product c (product a e₀)
  let b' := product e₁ (product b d)
  have hₐ : Smooth a' := hc.smooth.clm_comp (ha.clm_comp h₀.smooth)
  have hᵦ : Smooth b' := h₁.smooth.clm_comp (hb.clm_comp hd'.smooth)
  have hₐ' (x) : (a' x).IsInvertible :=
    (hc.invertible x).comp ((hai x).comp (h₀.invertible x))
  have hᵦ' (x) : (b' x).IsInvertible :=
    (h₁.invertible x).comp ((hbi x).comp (hd'.invertible x))
  have he : product a' b' = product c (product (product a b) d) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg (fun y => c x (a x y)) (e.apply_symm_apply (b x (d x u)))
  have h := add_same hk hₐ hₐ' hᵦ hᵦ'
  rw [he,hc.left,hd'.right] at h
  unfold a' b' at h
  rwa [hc.left,h₀.right,h₁.left,hd'.right] at h

theorem comp_iff (hd : 3 ≤ Module.finrank ℝ D)
    (ha : Smooth a) (hai : ∀ x, (a x).IsInvertible)
    (hb : Smooth b) (hbi : ∀ x, (b x).IsInvertible) :
    Extends (fun x => (a x).comp (b x)) ↔ (Extends a ↔ Extends b) :=
  product_iff hd ha hai hb hbi

end TwoLink.External.Spin
