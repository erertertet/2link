module

public import TwoLink.External.ConnectChange

/-!
# Agreement on the frontier of the handle block

The cutoff terms vanish all along the frontier. Thus the two closed
sets given by the block and the complement of its interior can be
used to define a map on path components by pasting.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends.Arc.Tube

open scoped Topology ContDiff
open Set Function Metric Filter MeridianAttach Connect Connect.Neck

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m} {A : M.Ends i}
    {B : A.Arc} (T : B.Tube)

lemma block_left : A.x.val ∈ T.block :=
  ⟨(-1,0),⟨by norm_num [Icc],mem_closedBall_self T.radius_pos.le⟩,
    (T.center _ (by norm_num [band])).trans B.source⟩

lemma block_right : A.y.val ∈ T.block :=
  ⟨(1,0),⟨by norm_num [Icc],mem_closedBall_self T.radius_pos.le⟩,
    (T.center _ (by norm_num [band])).trans B.target⟩

lemma interior_block {z : Box} (ht : |z.1| < 9/8) (hu : ‖z.2.1‖ < T.radius)
    (hw : |z.2.2| < T.radius) : T.e z ∈ interior T.block := by
  let U : Set Box := Ioo (-9/8:ℝ) (9/8) ×ˢ ball 0 T.radius
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hs : U ⊆ patch T.radius := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hz : z ∈ U := ⟨⟨by linarith [neg_le_abs z.1],by linarith [le_abs_self z.1]⟩,
    mem_ball_zero_iff.mpr (by rw [Prod.norm_def,Real.norm_eq_abs];exact max_lt hu hw)⟩
  exact mem_interior.mpr ⟨_,image_mono hs,
    T.e.isOpen_image_of_subset_source ho (hs.trans T.patch_source),mem_image_of_mem _ hz⟩

lemma frontier_model {z : Box} (hz : T.e z ∉ interior T.block) :
    cut T.radius z = stock z := by
  rcases lt_or_ge |z.1| (9/8) with ht | ht
  · rcases lt_or_ge ‖z.2.1‖ T.radius with hu | hu
    · have hw : T.radius ≤ |z.2.2| := le_of_not_gt fun h => hz (T.interior_block ht hu h)
      simp [cut,scalar,fade_zero T.radius_pos hw,stock]
    simp [cut,scalar,(rise_zero T.radius_pos).mpr hu,stock]
  simp [cut,scalar,taper_zero ht,stock]

namespace Change

variable {T} (D : T.Change)

lemma outside {w : E 5} (hw : w ∉ interior T.block) : D.f w = D.ready.f w := by
  by_cases hk : w ∈ T.block
  · obtain ⟨z,hz,rfl⟩ := hk
    rw [D.model _ (T.patch_zone hz),T.zone_old D.ready (T.patch_zone hz),
      replacement,T.frontier_model hw]
    rfl
  exact D.fixed _ hk

lemma outside_iff {w : E 5} (hw : w ∉ interior T.block) (j : Fin m) :
    D.f w = MeridianAttach.center M.a j ↔ w ∈ (M.P j).locus := by
  rw [D.outside hw,D.ready.fibre]

end Change
end TwoLink.External.Meridian.Trace.Ends.Arc.Tube
