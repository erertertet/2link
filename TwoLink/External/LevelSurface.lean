module

public import TwoLink.External.LevelCollar
public import TwoLink.External.LevelOrient
public import TwoLink.External.MorseRimTop

/-!
# Every interior regular level of a meridian sheet is orientable

One height direction and two disk directions give the extra
coordinates required by the ambient Jacobian construction.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Function Set Filter Topology Metric Manifold Ambient NormalForm Morse
open scoped ContDiff Topology Manifold

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

namespace FibreBody.Height

variable {B : FibreBody} (H : B.Height) {c : ℝ}

lemma compact_level (hc : c ≤ 1) : IsCompact (H.f ⁻¹' {c}) :=
  (H.compact_sublevel hc).of_isClosed_subset
    (isClosed_singleton.preimage H.smooth.continuous) (preimage_mono (singleton_subset_iff.mpr le_rfl))

lemma compact_space (hc : c ≤ 1) (L : Level 2 H.f c) : CompactSpace L.Space :=
  L.compact (H.compact_level hc)

lemma end_shift (hc : c ≤ 1) (L : Level 2 H.f c) : Nonempty (EndShift 3 H.f c) :=
  L.end_shift (H.compact_level hc)

lemma plane_collar (L : Level 2 H.f c) (P : EndShift 3 H.f c) (x : L.Space) :
    IsLocalDiffeomorphAt LevelFrame.model thickModel ∞
      (Prod.map (P.collar L) (id : E 2 → E 2)) ((x,0),0) := by
  have hd := P.collar_local L x
  refine NormalForm.local_inverse ?_ ?_ ?_ ?_ ?_
  · simp [ModelWithCorners.IsInteriorPoint,LevelFrame.model]
  · simp [ModelWithCorners.IsInteriorPoint,thickModel]
  · filter_upwards [continuousAt_fst.eventually (eventually_local hd)] with p hp
    exact hp.contMDiffAt.prodMap' contMDiffAt_id
  · apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_prodMap (p := ((x,(0:ℝ)),(0:E 2)))
      (hd.mdifferentiableAt (by simp)) mdifferentiableAt_id,mfderiv_id]
    exact (P.collar_deriv L x).prodMap injective_id
  simp [Module.finrank_prod]

end FibreBody.Height

namespace Meridian.Trace.State.Sheet

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} (A : S.Sheet i B) {c : ℝ}

include A in
theorem level_orientation (hs : S.Regular) (H : B.Height) (hc : c < 1)
    (Y : Level 2 H.f c) : Nonempty (Curve.Orientation Y.Space) := by
  have hi : H.f ⁻¹' {c} ⊆ _root_.interior B.K :=
    fun x hx => (H.interior x).mpr ((show H.f x = c from hx).trans_lt hc)
  obtain ⟨T⟩ := A.product hs (H.compact_level hc.le) hi
  obtain ⟨P⟩ := H.end_shift hc.le Y
  let f := Prod.map (P.collar Y) (id : E 2 → E 2)
  let e := T.g ∘ f
  have hj (x : Y.Space) : f ((x,0),0) ∈ (H.f ⁻¹' {c}) ×ˢ ball (0:E 2) T.r := by
    refine ⟨?_,mem_ball_self T.pos⟩
    change H.f (P.collar Y (x,0)) = c
    rw [P.collar_zero,Y.height]
  have he (x : Y.Space) :
      IsLocalDiffeomorphAt LevelFrame.model (𝓡 5) ∞ e ((x,0),0) := by
    have hm := T.smooth _ (hj x)
    apply (H.plane_collar Y P x).comp (𝓡 5) S.V.Y
    refine NormalForm.local_inverse ?_ ?_ ?_ (hm.isDiffImmersionAt (by simp)) ?_
    · simp [ModelWithCorners.IsInteriorPoint,thickModel]
    · simp [ModelWithCorners.IsInteriorPoint]
    · filter_upwards [IsOpen.isImmersionAt.mem_nhds hm] with z hz
      exact (show IsImmersionAt thickModel (𝓡 5) ∞ T.g z from hz).contMDiffAt
    simp [Module.finrank_prod]
  have hsm : ContMDiff (𝓡 2) (𝓡 5) ∞ (fun x : Y.Space => e ((x,0),0)) := fun x =>
    (he x).contMDiffAt.comp (f := fun y : Y.Space => ((y,(0:ℝ)),(0:E 2))) x
      ((contMDiffAt_id.prodMk contMDiffAt_const).prodMk contMDiffAt_const)
  let F : LevelFrame.Block Y.Space S.V.Y S.k := ⟨e,he,S.frame.along hsm (fun x => T.into _ (hj x))⟩
  exact ⟨F.orientation⟩

end Meridian.Trace.State.Sheet
end TwoLink.External
