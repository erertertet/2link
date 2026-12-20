module

public import TwoLink.External.SpinMatch
public import TwoLink.External.SpinTwice
public import TwoLink.External.SpinRoot

/-!
# The two choices of a framing on a circle

Make all but the distinguished two columns extend by successively
straightening a single vector. The remaining obstruction comes from
a nonzero complex scalar. A single turn, if needed, makes its inverse
a square. The square extends using the extra dimension.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Function FrameTube
open scoped ContDiff Manifold

variable {A D F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

def change (a : Sphere 1 → E 2 × D →L[ℝ] F) (q : Sphere 1 → ℂ) (x : Sphere 1) :=
  (a x).comp ((rotate (q x)).prodMap (ContinuousLinearMap.id ℝ D))

lemma change_apply (a : Sphere 1 → E 2 × D →L[ℝ] F) (q : Sphere 1 → ℂ) (x : Sphere 1)
    (u : E 2) (v : D) : change a q x (u,v) = a x (rotate (q x) u,v) := rfl

lemma change_one (a : Sphere 1 → E 2 × D →L[ℝ] F) :
    change a (fun _ => 1) = a := by
  funext x
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  rw [change_apply,rotate_one]
  rfl

lemma change_mul (a : Sphere 1 → E 2 × D →L[ℝ] F) (q r : Sphere 1 → ℂ) :
    change a (fun x => q x * r x) = change (change a q) r := by
  funext x
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  rw [change_apply,change_apply,change_apply,rotate_mul]
  rfl

lemma change_unit (a : Sphere 1 → E 2 × D →L[ℝ] F) : change a unit = twist a := rfl

lemma change_square {a : Sphere 1 → E 2 × D →L[ℝ] F} {q : Sphere 1 → ℂ}
    {r : Sphere 1 → ℂ} [FiniteDimensional ℝ D] (hd : 0 < Module.finrank ℝ D)
    (hc : Extends (change a q)) (hs : Smooth r) (hn : ∀ x, r x ≠ 0)
    (hr : Root r) : Extends (change a (fun x => q x * r x)) := by
  obtain ⟨v,hv,he⟩ := hr
  have hs' := root_smooth hs hn hv he
  have hn' (x) : v x ≠ 0 := fun h => hn x ((he x).symm.trans (by simp [h]))
  rw [change_mul]
  have h := hc.comp (square hd hs' hn')
  simp only [he] at h
  exact h

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]
  {a : Sphere 1 → E 2 × D →L[ℝ] F}

theorem reduce (hf : Module.finrank ℝ F = 2 + Module.finrank ℝ D) (hs : Smooth a)
    (hi : ∀ x, (a x).IsInvertible) :
    ∃ q : Sphere 1 → ℂ, Smooth q ∧ (∀ x, q x ≠ 0) ∧ Extends (change a q) := by
  let e := ContinuousLinearEquiv.prodComm ℝ D (E 2)
  let b := fun x => (a x).comp e.toContinuousLinearMap
  have hb : Smooth b := precomp hs _
  have hbi (x) : Injective (b x) := (hi x).injective.comp e.injective
  obtain ⟨q,hq,hn,B,hB,hBi,he⟩ :=
    MatchPlane.fit (hf.trans (Nat.add_comm _ _)) hb hbi
  refine ⟨q,hq,hn,fun z => (B z).comp e.symm.toContinuousLinearMap,
    hB.clm_comp contDiff_const,fun z => Match.invertible ?_ ((hBi z).comp e.symm.injective),?_⟩
  · rw [Module.finrank_prod,finrank_euclideanSpace_fin,hf]
  · intro x
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    exact he x v u

theorem dichotomy (hd : 0 < Module.finrank ℝ D) (hf : Module.finrank ℝ F = 2 + Module.finrank ℝ D)
    (hs : Smooth a) (hi : ∀ x, (a x).IsInvertible) :
    Extends a ∨ Extends (twist a) := by
  obtain ⟨q,hq,hn,hc⟩ := reduce hf hs hi
  have hq' := smooth_inv hq hn
  have hn' (x) := inv_ne_zero (hn x)
  rcases root_choice hq'.continuous hn' with hr|hr
  · left
    have he : (fun x => q x * (q x)⁻¹) = fun _ => 1 := funext fun x => mul_inv_cancel₀ (hn x)
    simpa only [he,change_one] using change_square hd hc hq' hn' hr
  · right
    have he : (fun x => q x * ((q x)⁻¹ * unit x)) = unit :=
      funext fun x => mul_inv_cancel_left₀ (hn x) _
    simpa only [he,change_unit] using change_square hd hc (smooth_mul hq' unit_smooth)
      (fun x => mul_ne_zero (hn' x) (unit_ne x)) hr

end TwoLink.External.Spin
