module

public import TwoLink.External.MorseHandleFlip
public import TwoLink.External.MorseLevel
public import TwoLink.External.SurgeryManifold

/-!
# A surgery tube inside a regular level

A face chart presents the part of the level inside the handle as
a negative slice. Interchanging the coordinates presents the upper
face in the same form.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology Hyperbola SurgerySpace

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a d : ℝ} {S : Set X}

structure Face (k l : ℕ) (A : Level n f a) (S : Set X) (d : ℝ) where
  pos : 0 < d
  read : X → E k × E l
  draw : E k × E l → X
  height_read : ∀ x, f x = a → x ∉ S → height (read x) = -d
  width_read : ∀ x, f x = a → x ∉ S → width (read x) < d^2
  draw_read : ∀ x, f x = a → x ∉ S → draw (read x) = x
  smooth_read : ∀ x, f x = a → x ∉ S →
    ContMDiffAt (𝓡 (n+1)) 𝓘(ℝ,E k × E l) ∞ read x
  level : ∀ z, height z = -d → width z < d^2 → f (draw z) = a
  inside : ∀ z, height z = -d → width z < d^2 → draw z ∉ S
  read_draw : ∀ z, height z = -d → width z < d^2 → read (draw z) = z
  smooth_draw : ∀ z, height z = -d → width z < d^2 →
    ContMDiffAt 𝓘(ℝ,E k × E l) (𝓡 (n+1)) ∞ draw z
  closed : IsClosed S

namespace Face

variable {p q : ℕ} {A : Level n f a} (F : Face (p+1) (q+1) A S d)

def param (z : Patch p q) : A.Space :=
  A.point (F.draw (cap d z)) (F.level _ (cap_height F.pos z) (cap_width F.pos z))

def inverse (x : A.Space) : Patch p q := readCap d (F.read (A.incl x))

lemma incl_param (z : Patch p q) : A.incl (F.param z) = F.draw (cap d z) := rfl

lemma read_param (z : Patch p q) : F.read (A.incl (F.param z)) = cap d z :=
  F.read_draw _ (cap_height F.pos z) (cap_width F.pos z)

lemma param_in (z : Patch p q) : A.incl (F.param z) ∉ S :=
  F.inside _ (cap_height F.pos z) (cap_width F.pos z)

lemma inverse_param (z : Patch p q) : F.inverse (F.param z) = z := by
  rw [inverse,F.read_param,read_cap F.pos]

lemma param_inverse {x : A.Space} (hx : A.incl x ∉ S) : F.param (F.inverse x) = x := by
  have hh := F.height_read _ (A.height x) hx
  have hw := F.width_read _ (A.height x) hx
  apply A.injective
  rw [F.incl_param,inverse,(cap_properties F.pos hh hw).2.2,F.draw_read _ (A.height x) hx]

variable [IsManifold (𝓡 (n+1)) ∞ X]

lemma param_smooth : ContMDiff (Model p q) (𝓡 n) ∞ F.param := by
  intro z
  apply A.lift_smooth
  exact (F.smooth_draw _ (cap_height F.pos z) (cap_width F.pos z)).comp z
    (cap_smooth p q F.pos z)

lemma inverse_smooth {x : A.Space} (hx : A.incl x ∉ S) :
    ContMDiffAt (𝓡 n) (Model p q) ∞ F.inverse x :=
  (readCap_smooth F.pos (F.height_read _ (A.height x) hx)
    (F.width_read _ (A.height x) hx)).comp x
      ((F.smooth_read _ (A.height x) hx).comp x (A.incl_smooth x))

def chart : OpenPartialHomeomorph (Patch p q) A.Space where
  toFun := F.param
  invFun := F.inverse
  source := univ
  target := A.incl ⁻¹' Sᶜ
  map_source' z _ := F.param_in z
  map_target' _ _ := mem_univ _
  left_inv' z _ := F.inverse_param z
  right_inv' _ h := F.param_inverse h
  open_source := isOpen_univ
  open_target := F.closed.isOpen_compl.preimage A.continuous
  continuousOn_toFun := F.param_smooth.continuous.continuousOn
  continuousOn_invFun _ hx := (F.inverse_smooth hx).continuousAt.continuousWithinAt

def tube : Tube A.Space p q where
  map := F.param
  emb := IsOpenEmbedding.of_continuous_injective_isOpenMap F.param_smooth.continuous
    (show LeftInverse F.inverse F.param from F.inverse_param).injective
    (fun _ h => F.chart.isOpen_image_of_subset_source h (subset_univ _))

lemma tube_range {x : A.Space} : x ∈ range F.tube.map ↔ A.incl x ∉ S := by
  constructor
  · rintro ⟨z,rfl⟩
    exact F.param_in z
  exact fun h => ⟨_,F.param_inverse h⟩

def partialDiffeo : PartialDiffeomorph (Model p q) (𝓡 n) (Patch p q) A.Space ∞ :=
  ⟨F.chart.toPartialEquiv,F.chart.open_source,F.chart.open_target,
    F.param_smooth.contMDiffOn,fun _ h => (F.inverse_smooth h).contMDiffWithinAt⟩

theorem local_diffeo : IsLocalDiffeomorph (Model p q) (𝓡 n) ∞ F.tube.map :=
  fun z => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ F.partialDiffeo (mem_univ z)

theorem tube_smooth : F.tube.Smooth n := by
  have : Fact (Module.finrank ℝ (E (p+1)) = p+1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨immersion_of_pointwise fun z => ?_,F.tube.emb.isEmbedding⟩
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall F.param_smooth)
    ((F.local_diffeo z).isDiffImmersionAt (by simp)) ?_
  · simp [ModelWithCorners.IsInteriorPoint,Model]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro R hr
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,hr]),by simp⟩

end Face

end TwoLink.External.Morse
