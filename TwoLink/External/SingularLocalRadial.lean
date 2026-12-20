module

public import TwoLink.External.SingularSphere

/-!
# Complements of bounded convex subsets

Radially expanding from a point of a bounded convex set K shows that
the inclusion of the complement of K into the punctured vector space
is a homotopy equivalence. In Euclidean space this computes the homology
of the complement, including the vanishing above the sphere dimension.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Local

open Set Metric SphereCharts
open scoped unitInterval
open Ambient (H)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set F} {x : F} {r : ℝ}

private def stretch (x : F) (r t : ℝ) (y : F) : F :=
  x + (1 + t * (r / ‖y - x‖)) • (y - x)

private lemma stretch_mem (hc : Convex ℝ K) (hx : x ∈ K) (hr : 0 ≤ r)
    (t : I) (y : ↥Kᶜ) : stretch x r t y ∉ K := by
  let b := 1 + t.val * (r / ‖y.val - x‖)
  have h : 1 ≤ b := le_add_of_nonneg_right (mul_nonneg t.property.1
    (div_nonneg hr (norm_nonneg _)))
  have hb : 0 < b := zero_lt_one.trans_le h
  intro e
  have hh := hc.add_smul_sub_mem hx e (show b⁻¹ ∈ Icc (0:ℝ) 1 from
    ⟨(inv_pos.mpr hb).le,inv_le_one_of_one_le₀ h⟩)
  change x + b⁻¹ • (x + b • (y.val - x) - x) ∈ K at hh
  rw [add_sub_cancel_left,inv_smul_smul₀ hb.ne',add_sub_cancel] at hh
  exact y.property hh

private lemma stretch_continuous (hx : x ∈ K) (r : ℝ) :
    Continuous (fun p : I × ↥Kᶜ => stretch x r p.1 p.2) := by
  have hy : Continuous (fun p : I × ↥Kᶜ => p.2.val - x) :=
    (continuous_subtypeVal.comp continuous_snd).sub continuous_const
  have hn (p : I × ↥Kᶜ) : ‖p.2.val - x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => p.2.property (e.symm ▸ hx))
  exact continuous_const.add ((continuous_const.add
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_const.div hy.norm hn))).smul hy)

private lemma stretch_away (hK : K ⊆ ball x r) (hr : 0 < r) (y : ↥({x}ᶜ : Set F)) :
    stretch x r 1 y ∉ K := by
  have hy : 0 < ‖y.val - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr y.property)
  intro h
  have e := mem_ball.mp (hK h)
  rw [dist_eq_norm,stretch,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    one_mul,abs_of_pos (add_pos zero_lt_one (div_pos hr hy)),add_mul,
    one_mul,div_mul_cancel₀ _ hy.ne'] at e
  exact (not_lt_of_ge (le_add_of_nonneg_left hy.le)) e

private lemma stretch_homotopy (hc : Convex ℝ K) (hx : x ∈ K) (hr : 0 ≤ r)
    (g : C(↥Kᶜ,↥Kᶜ)) (hg : ∀ y, (g y).val = stretch x r 1 y) :
    g.Homotopic (.id _) := by
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun p => ⟨_,stretch_mem hc hx hr p.1 p.2⟩,
    (stretch_continuous hx r).subtype_mk _⟩,?_,fun y => Subtype.ext (hg y).symm⟩⟩
  intro y
  apply Subtype.ext
  change stretch x r 0 y.val = y.val
  rw [stretch,zero_mul,add_zero,one_smul,add_sub_cancel]

theorem complement_equiv (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hx : x ∈ K) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥Kᶜ ↥({x}ᶜ : Set F),
      e.toFun = .inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) := by
  obtain ⟨r,hK⟩ := (isBounded_iff_subset_ball x).mp hb
  have hr : 0 < r := by simpa using mem_ball.mp (hK hx)
  let g : C(↥({x}ᶜ : Set F),↥Kᶜ) :=
    ⟨fun y => ⟨_,stretch_away hK hr y⟩,
      ((stretch_continuous (mem_singleton x) r).comp
        ((continuous_const (y := (1:I))).prodMk continuous_id)).subtype_mk _⟩
  exact ⟨⟨.inclusion (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)),g,
    stretch_homotopy hc hx hr.le _ (fun _ => rfl),
    stretch_homotopy (convex_singleton x) (mem_singleton x) hr.le _ (fun _ => rfl)⟩,rfl⟩

def punctured_equiv {n : ℕ} (x : Space (n+1)) :
    ContinuousMap.HomotopyEquiv ↥({x}ᶜ : Set (Space (n+1))) (Sphere n) := by
  let e := Homeomorph.subRight x
  have h : e '' {x}ᶜ = {0}ᶜ := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    exact not_congr sub_eq_zero.symm
  let t := (e.image _).trans (Homeomorph.setCongr h)
  exact (t.trans (overlap (n+1)).symm).toHomotopyEquiv.trans (lower n)

theorem sphere_above {k n : ℕ} (h : n < k) : Subsingleton (H k (Sphere n)) := by
  induction n generalizing k with
  | zero =>
    have : Finite (Sphere 0) := finite_univ_iff.mp
      (((finite_singleton (-pole 0)).insert (pole 0)).subset (fun x _ => zero_pair x))
    exact ModuleCat.isZero_iff_subsingleton.mp
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat ℤ) k (ModuleCat.of ℤ ℤ) (TopCat.of (Sphere 0)) (Nat.ne_of_gt h))
  | succ n ih =>
    match k with
    | 0 | 1 => omega
    | k+2 =>
      have := ih (Nat.succ_lt_succ_iff.mp h)
      exact (shift n k).injective.subsingleton

end TwoLink.Singular.Local
