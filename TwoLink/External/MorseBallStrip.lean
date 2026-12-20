module

public import TwoLink.External.MorseBallEnds

/-!
# The regular annulus from the first level to the prescribed boundary

The angular identification on the boundary is a genuine diffeomorphism.
Both end formulas hold on ambient neighborhoods of the seam levels.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height}
open SurgerySpace

variable {P : H.Center}
open Start

variable {S : Start P} {C : B.Collar}

structure Strip (S : Start P) (C : B.Collar) where
  Q : Collared S.lower (upper C H)

namespace Strip

theorem exists_strip (S : Start P) (C : B.Collar)
    (hu : (points 3 H.f B.K).Subsingleton) : Nonempty (Strip S C) := by
  refine (collared_band S.lower (upper C H) H.smooth S.below (H.compact_band _ le_rfl)
    ?_).map Strip.mk
  intro y hy hc
  have he := hu P.mem ⟨(H.mem _).mpr hy.2,hc⟩
  exact S.gap.not_ge (he.symm ▸ hy.1)

variable (T : Strip S C)

def endMap (w : Sphere 2) := T.Q.go (S.start w,1-S.a)

lemma last : 1-S.a ∈ Icc 0 (1-S.a) := right_mem_Icc.mpr (sub_nonneg.mpr S.below.le)

lemma end_height (w : Sphere 2) : H.f (T.endMap w) = 1 := by
  rw [endMap,(T.Q.forward _ (S.start_height w) _ (last (S := S))).height]
  simp only [S.start_height,one_mul,add_sub_cancel]

lemma end_target (w : Sphere 2) : T.endMap w ∈ C.target :=
  C.covers ((H.boundary _).mpr (T.end_height w))

lemma end_smooth (w : Sphere 2) : ContMDiffAt (𝓡 2) (𝓡 3) ∞ T.endMap w :=
  (T.Q.forward _ (S.start_height w) _ (last (S := S))).smooth.comp w
    ((S.start_smooth w).prodMk contMDiffAt_const)

lemma from_rim (w : Sphere 2) :
    Valid 3 H.f (-1) T.Q.back T.Q.go (B.c (w,0),1-S.a) := by
  apply T.Q.reverse _ _ last
  rw [add_sub_cancel]
  exact (H.boundary _).mp (B.rim_frontier w)

lemma start_rim (w : Sphere 2) : H.f (T.Q.back (B.c (w,0),1-S.a)) = S.a := by
  rw [(T.from_rim w).height]
  simp only [(H.boundary _).mp (B.rim_frontier w)]
  ring

lemma end_eq (w : Sphere 2) : B.c ((C.inv (T.endMap w)).1,0) = T.endMap w := by
  have h := T.end_target w
  have ht := (C.boundary h).mp ((H.boundary _).mpr (T.end_height w))
  rw [← ht,Collar.time,Prod.mk.eta,C.inv_right h]

def h : Sphere 2 ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Sphere 2 where
  toFun w := (C.inv (T.endMap w)).1
  invFun w := angle (P := P) (T.Q.back (B.c (w,0),1-S.a))
  left_inv w := by
    dsimp only
    rw [T.end_eq]
    have he : T.Q.back (T.endMap w,1-S.a) = S.start w :=
      (T.Q.forward _ (S.start_height w) _ last).cancel
    rw [he,S.angle_start]
  right_inv w := by
    dsimp only
    rw [endMap,S.start_angle (T.start_rim w)]
    have he : T.Q.go (T.Q.back (B.c (w,0),1-S.a),1-S.a) = B.c (w,0) := (T.from_rim w).cancel
    rw [he,C.inv_left (C.zero w)]
  contMDiff_toFun w := ((C.inv_smooth (T.end_target w)).comp w (T.end_smooth w)).fst
  contMDiff_invFun w := by
    have hc : ContMDiffAt (𝓡 2) RimModel ∞ (fun x : Sphere 2 => (x,(0:ℝ))) w :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hs := (B.smooth w).self_of_nhds.comp w hc
    have hg : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun x => T.Q.back (B.c (x,0),1-S.a)) w :=
      (T.from_rim w).smooth.comp w (hs.prodMk contMDiffAt_const)
    have hq := (S.angle_smooth_at (T.start_rim w)).comp w hg
    exact hq

def path (r : ℝ) (w : Sphere 2) := T.Q.go (S.start w,S.R.g r-S.a)

lemma time {r : ℝ} (hr : r ∈ Icc S.s 1) : S.R.g r-S.a ∈ Icc 0 (1-S.a) := by
  have hs : S.s ∈ Icc 0 1 := ⟨S.pos.le,S.lt.le⟩
  have ht : r ∈ Icc 0 1 := ⟨S.pos.le.trans hr.1,hr.2⟩
  exact ⟨sub_nonneg.mpr (S.R.strict.monotoneOn hs ht hr.1),
    sub_le_sub (S.R.strict.monotoneOn ht (right_mem_Icc.mpr zero_le_one) hr.2
      |>.trans_eq S.R.one) le_rfl⟩

lemma path_height {r : ℝ} (hr : r ∈ Icc S.s 1) (w : Sphere 2) :
    H.f (T.path r w) = S.R.g r := by
  rw [path,(T.Q.forward _ (S.start_height w) _ (time hr)).height]
  simp only [S.start_height,one_mul,add_sub_cancel]

lemma path_cancel {r : ℝ} (hr : r ∈ Icc S.s 1) (w : Sphere 2) :
    T.Q.back (T.path r w,S.R.g r-S.a) = S.start w :=
  (T.Q.forward _ (S.start_height w) _ (time hr)).cancel

lemma path_onto {r : ℝ} (hr : r ∈ Icc S.s 1) {y : B.X} (hy : H.f y = S.R.g r) :
    ∃ w, T.path r w = y := by
  have hv := T.Q.reverse y _ (time hr) (by rwa [add_sub_cancel])
  have he : H.f (T.Q.back (y,S.R.g r-S.a)) = S.a := by
    rw [hv.height]
    simp only [hy]
    ring
  refine ⟨angle (P := P) (T.Q.back (y,S.R.g r-S.a)),?_⟩
  rw [path,S.start_angle he]
  exact hv.cancel

def args (S : Start P) (q : ℝ × Sphere 2) := (S.start q.2,S.R.g q.1-S.a)

lemma args_cont (S : Start P) : Continuous (args S) :=
  (S.start_smooth.continuous.comp continuous_snd).prodMk
    ((S.R.smooth.continuous.comp continuous_fst).sub continuous_const)

lemma start_near (w : Sphere 2) :
    ∀ᶠ q in 𝓝 (S.s,w), T.path q.1 q.2 = P.draw ((S.R.scale*q.1) • q.2.val) := by
  have hc := (args_cont S).tendsto (S.s,w)
  rw [show args S (S.s,w) = (S.start w,0) from Prod.ext rfl (sub_self _)] at hc
  filter_upwards [hc.eventually (T.Q.start _ (S.start_height w)),
    continuousAt_fst.eventually (lt_mem_nhds S.pos),
    continuousAt_fst.eventually (gt_mem_nhds S.cut)] with q hq hp ht
  exact (hq (S.start_height q.2)).trans (S.lower_eq _ hp ht)

lemma end_near (w : Sphere 2) :
    ∀ᶠ q in 𝓝 ((1:ℝ),w), T.path q.1 q.2 = B.c (T.h q.2,1-q.1) := by
  have hc := (args_cont S).tendsto ((1:ℝ),w)
  rw [show args S (1,w) = (S.start w,1-S.a) from Prod.ext rfl (congrArg (· - S.a) S.R.one)] at hc
  filter_upwards [hc.eventually (T.Q.finish _ (S.start_height w)),
    continuousAt_fst.eventually S.R.far] with q hq hr
  have h : T.path q.1 q.2 =
      (upper C H).lift.go (T.endMap q.2,(S.R.g q.1-S.a)-(1-S.a)) := hq (S.start_height q.2)
  have he : B.c (T.h q.2,0) = T.endMap q.2 := T.end_eq _
  rw [h,← he,upper_eq,hr,sub_sub_sub_cancel_right,neg_sub]

end Strip
end TwoLink.External.FibreBody.Height
