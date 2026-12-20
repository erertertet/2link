module

public import TwoLink.External.MorseRimInverse
public import TwoLink.External.SurgeryCollar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Products of local coordinate changes and time compression
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace NormalForm

variable {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H G K R : Type} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace K]
  [TopologicalSpace R]
  {L : ModelWithCorners ℝ A H} {J : ModelWithCorners ℝ B G}
  {U : ModelWithCorners ℝ C K} {V : ModelWithCorners ℝ D R}
  {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [ChartedSpace H X] [ChartedSpace G Y] [ChartedSpace K Z] [ChartedSpace R W]
  {f : X → Y} {g : Z → W} {x : X} {z : Z}

lemma Change.of_local (h : IsLocalDiffeomorphAt L J ∞ f x) :
    Change L J f h.localInverse x (f x) :=
  ⟨rfl,(eventually_local h).mono fun _ hi => hi.contMDiffAt,
    (eventually_local h.localInverse_isLocalDiffeomorphAt).mono fun _ hi => hi.contMDiffAt,
    h.localInverse_eventuallyEq_left,h.localInverse_eventuallyEq_right⟩

lemma product_local (hf : IsLocalDiffeomorphAt L J ∞ f x)
    (hg : IsLocalDiffeomorphAt U V ∞ g z) :
    IsLocalDiffeomorphAt (L.prod U) (J.prod V) ∞ (Prod.map f g) (x,z) := by
  have a := Change.of_local hf
  have b := Change.of_local hg
  refine Change.local_diffeo (g := Prod.map hf.localInverse hg.localInverse)
    (q := (f x,g z)) ⟨rfl,?_,?_,?_,?_⟩
  · filter_upwards [continuousAt_fst.eventually a.forward,
      continuousAt_snd.eventually b.forward] with p hp hq
    exact hp.prodMap' hq
  · filter_upwards [continuousAt_fst.eventually a.backward,
      continuousAt_snd.eventually b.backward] with p hp hq
    exact hp.prodMap' hq
  · filter_upwards [continuousAt_fst.eventually a.left,
      continuousAt_snd.eventually b.left] with p hp hq
    exact Prod.ext hp hq
  filter_upwards [continuousAt_fst.eventually a.right,
    continuousAt_snd.eventually b.right] with p hp hq
  exact Prod.ext hp hq

lemma identity_local (L : ModelWithCorners ℝ A H) (x : X) :
    IsLocalDiffeomorphAt L L ∞ id x :=
  (Diffeomorph.refl L X ∞).isLocalDiffeomorph x

end NormalForm

namespace SurgerySpace.Shrink

theorem local_compress {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (compress r) := fun t =>
  NormalForm.local_inverse (by simp [ModelWithCorners.IsInteriorPoint])
    (by simp [ModelWithCorners.IsInteriorPoint])
    (Eventually.of_forall (smooth r).contMDiff) (immersion hr t) rfl

end SurgerySpace.Shrink

namespace NormalForm

def scale (s : ℝ) (hs : s ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  { toFun := fun x => s*x
    invFun := fun x => x/s
    left_inv := fun _ => mul_div_cancel_left₀ _ hs
    right_inv := fun _ => mul_div_cancel₀ _ hs
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => by simp only [RingHom.id_apply,smul_eq_mul]; ring
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_id.div_const _ }

end NormalForm

end TwoLink.External
