module

public import TwoLink.External.SpinDichotomy

/-!
# Cancellation of extending frames

Inverting a family over the disk preserves smoothness. This gives
cancellation on either side, and the double-turn extension can be used
in both directions.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Function FrameTube
open scoped ContDiff Manifold

variable {A B D F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def product (a : Sphere 1 → D →L[ℝ] F) (b : Sphere 1 → A →L[ℝ] D) (x : Sphere 1) :=
  (a x).comp (b x)

def inverse (a : Sphere 1 → A →L[ℝ] F) (x : Sphere 1) := (a x).inverse

lemma assoc (a : Sphere 1 → D →L[ℝ] F) (b : Sphere 1 → B →L[ℝ] D)
    (c : Sphere 1 → A →L[ℝ] B) :
    product (product a b) c = product a (product b c) :=
  funext fun _ => ContinuousLinearMap.comp_assoc _ _ _

lemma Extends.join {a : Sphere 1 → D →L[ℝ] F} {b : Sphere 1 → A →L[ℝ] D}
    (ha : Extends a) (hb : Extends b) : Extends (product a b) := ha.comp hb

lemma Extends.invertible {a : Sphere 1 → A →L[ℝ] F} (ha : Extends a) (x) :
    (a x).IsInvertible := by
  obtain ⟨_,_,hi,he⟩ := ha
  rw [← he]
  exact hi _

lemma Extends.smooth {a : Sphere 1 → A →L[ℝ] F} (ha : Extends a) : Smooth a := by
  obtain ⟨G,hs,_,he⟩ := ha
  have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← show (fun x : Sphere 1 => G x.val) = a from funext he]
  exact hs.contMDiff.comp contMDiff_coe_sphere

lemma Extends.inv [FiniteDimensional ℝ A] {a : Sphere 1 → A →L[ℝ] F}
    (ha : Extends a) : Extends (inverse a) := by
  obtain ⟨G,hs,hi,he⟩ := ha
  refine ⟨fun z => (G z).inverse,contDiff_iff_contDiffAt.mpr (fun z =>
    (hi z).contDiffAt_map_inverse.comp z hs.contDiffAt),
    fun z => (hi z).inverse,fun x => ?_⟩
  exact congrArg ContinuousLinearMap.inverse (he x)

lemma inverse_iff [FiniteDimensional ℝ A] [FiniteDimensional ℝ F] {a : Sphere 1 → A →L[ℝ] F}
    (hi : ∀ x, (a x).IsInvertible) : Extends (inverse a) ↔ Extends a := by
  refine ⟨fun h => ?_,Extends.inv⟩
  have he : inverse (inverse a) = a := funext fun x => (hi x).inverse_inverse
  exact he ▸ h.inv

lemma Extends.left [FiniteDimensional ℝ D] {a : Sphere 1 → D →L[ℝ] F}
    (ha : Extends a) (b : Sphere 1 → A →L[ℝ] D) :
    Extends (product a b) ↔ Extends b := by
  refine ⟨fun h => ?_,ha.join⟩
  have he : product (inverse a) (product a b) = b := by
    funext x
    apply ContinuousLinearMap.ext
    exact fun _ => (ha.invertible x).inverse_apply_eq.mpr rfl
  exact he ▸ ha.inv.join h

lemma Extends.right [FiniteDimensional ℝ A] {b : Sphere 1 → A →L[ℝ] D}
    (hb : Extends b) (a : Sphere 1 → D →L[ℝ] F) :
    Extends (product a b) ↔ Extends a := by
  refine ⟨fun h => ?_,fun h => h.join hb⟩
  have he : product (product a b) (inverse b) = a := by
    funext x
    apply ContinuousLinearMap.ext
    exact fun _ => congrArg (a x) ((hb.invertible x).inverse_apply_eq.mp rfl).symm
  exact he ▸ h.join hb.inv

def single (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (x : Sphere 1) :=
  (rotation x).prodMap (ContinuousLinearMap.id ℝ D)

lemma single_smooth : Smooth (single D) :=
  rotation_smooth.clm_prodMap contMDiff_const

lemma single_invertible (x) : (single D x).IsInvertible := by
  obtain ⟨e,he⟩ := rotation_invertible x
  exact ⟨e.prodCongr (ContinuousLinearEquiv.refl ℝ D),by unfold single; rw [← he]; rfl⟩

lemma twist_eq (a : Sphere 1 → E 2 × D →L[ℝ] F) :
    twist a = product a (single D) := rfl

variable [FiniteDimensional ℝ D]

lemma twice_product (hd : 0 < Module.finrank ℝ D) :
    Extends (product (single D) (single D)) := twice D hd

theorem twist_twist (hd : 0 < Module.finrank ℝ D)
    (a : Sphere 1 → E 2 × D →L[ℝ] F) : Extends (twist (twist a)) ↔ Extends a := by
  rw [twist_eq,twist_eq,assoc]
  exact (twice_product hd).right a

end TwoLink.External.Spin
