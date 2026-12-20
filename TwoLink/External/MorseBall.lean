module

public import TwoLink.External.MorseBallRadial
public import TwoLink.External.FibreLoose

/-!
# A compact body with just one Morse critical point is a ball

The map comes from the chart at the minimum and the product coordinates
on the remaining band. The prescribed end shifts make both formulas agree
on an open annulus. A local left inverse proves full ambient rank even at
the rim, where the parametrization agrees with the given collar up to a
diffeomorphism of the sphere.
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
namespace Strip

variable (T : Strip S C) {x y : E 3}

def parameter (S : Start P) (x : E 3) : B.X × ℝ :=
  (S.start (unit x),S.R.g ‖x‖ - S.a)

lemma parameter_smooth (S : Start P) (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) (timeModel 3) ∞ (parameter S) x := by
  have hn : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ hx
  exact ((S.start_smooth _).comp x (unit_smooth hx)).prodMk
    (((S.R.smooth.contDiffAt.comp x hn).sub contDiffAt_const).contMDiffAt)

lemma smooth (hx : ‖x‖ ≤ 1) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ T.fill x := by
  rcases lt_or_ge ‖x‖ S.s with h|h
  · have hs : ContDiff ℝ ∞ (fun z : E 3 => S.R.scale • z) :=
      by fun_prop
    exact ((P.draw_smooth _ (central_mem h.le)).comp x hs.contDiffAt.contMDiffAt).congr_of_eventuallyEq
      (T.near_center h)
  have hv := T.Q.forward _ (S.start_height (unit x)) _ (time ⟨h,hx⟩)
  exact (hv.smooth.comp x (parameter_smooth S (norm_pos_iff.mp
    (S.pos.trans_le h)))).congr_of_eventuallyEq (T.near_shell h)

lemma rank_of_left {f : E 3 → B.X} {j : B.X → E 3}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (hj : MDifferentiableAt (𝓡 3) (𝓡 3) j (f x))
    (he : j ∘ f =ᶠ[𝓝 x] id) : Injective (mfderiv (𝓡 3) (𝓡 3) f x) := by
  have hc := mvfderiv_comp x hj (hf.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv,he.fderiv_eq,fderiv_id] at hc
  intro v w hv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  change (ContinuousLinearMap.id ℝ (E 3) ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)) v =
    (ContinuousLinearMap.id ℝ (E 3) ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)) w
  rw [hc,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv]

lemma central_rank (hx : ‖x‖ < S.s) : Injective (mfderiv (𝓡 3) (𝓡 3) T.fill x) := by
  have hm : T.fill x ∈ P.source := by rw [T.central hx]; exact P.back (central_mem hx.le)
  have hj : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => S.R.scale⁻¹ • P.read y) (T.fill x) :=
    (show ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun _ => S.R.scale⁻¹) (T.fill x)
      from contMDiffAt_const).smul (P.read_smooth _ hm)
  apply rank_of_left (T.smooth (hx.trans S.lt).le) (hj.mdifferentiableAt (by simp))
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  change S.R.scale⁻¹ • P.read (T.fill z) = z
  rw [T.central hz,P.right _ (central_mem (le_of_lt hz)),inv_smul_smul₀ S.R.pos.ne']

def direction (z : B.X) : E 3 :=
  (angle (P := P) (T.Q.back (z,H.f z-S.a))).val

lemma direction_smooth {z : B.X} (hz : H.f z ∈ Icc S.a 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ T.direction z := by
  have : Fact (Module.finrank ℝ (E (2+1)) = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  have ht : H.f z-S.a ∈ Icc 0 (1-S.a) :=
    ⟨sub_nonneg.mpr hz.1,sub_le_sub hz.2 le_rfl⟩
  have hv := T.Q.reverse z _ ht (add_sub_cancel _ _).symm
  have he : H.f (T.Q.back (z,H.f z-S.a)) = S.a := by
    rw [hv.height]
    dsimp only
    ring
  have hp : ContMDiffAt (𝓡 3) (timeModel 3) ∞ (fun y => (y,H.f y-S.a)) z :=
    contMDiffAt_id.prodMk ((H.smooth z).sub contMDiffAt_const)
  have hs := (S.angle_smooth_at he).comp z (hv.smooth.comp z hp)
  exact ((contMDiff_coe_sphere (E := E (2+1)) (n := 2)) _).comp z hs

lemma recover (hx : ‖x‖ ∈ Icc S.s 1) :
    ∀ᶠ y in 𝓝 x, H.f (T.fill y) = S.R.g ‖y‖ ∧
      T.direction (T.fill y) = (unit y : Sphere 2).val := by
  have hs := parameter_smooth S (norm_pos_iff.mp (S.pos.trans_le hx.1))
  have hv : Valid 3 H.f 1 T.Q.go T.Q.back (parameter S x) :=
    T.Q.forward _ (S.start_height _) _ (time hx)
  filter_upwards [T.near_shell hx.1,hs.continuousAt.eventually hv] with y hy hq
  have hp : H.f (T.path ‖y‖ (unit y)) = S.R.g ‖y‖ := by
    change H.f (T.Q.go (parameter S y)) = _
    rw [hq.2.1]
    simp only [parameter,S.start_height,one_mul,add_sub_cancel]
  have hb : T.Q.back (T.path ‖y‖ (unit y),S.R.g ‖y‖-S.a) = S.start (unit y) := hq.2.2
  rw [hy,hp,direction,hp,hb,S.angle_start]
  exact ⟨rfl,rfl⟩

lemma shell_rank (hx : ‖x‖ ∈ Icc S.s 1) : Injective (mfderiv (𝓡 3) (𝓡 3) T.fill x) := by
  have hp := S.pos.trans_le hx.1
  obtain ⟨j,hj,he⟩ := S.R.inverse ⟨hp,hx.2⟩
  have hh := T.height hx.2
  rw [← hh] at hj
  have hd : H.f (T.fill x) ∈ Icc S.a 1 := by
    rw [hh]
    have ht := time hx
    constructor <;> linarith [ht.1,ht.2]
  have hl : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => j (H.f y) • T.direction y) (T.fill x) :=
    (hj.comp_mdifferentiableAt ((H.smooth _).mdifferentiableAt (by simp))).smul
      ((T.direction_smooth hd).mdifferentiableAt (by simp))
  apply rank_of_left (T.smooth hx.2) hl
  filter_upwards [T.recover hx,continuous_norm.continuousAt.eventually he,
    eventually_ne_nhds (norm_pos_iff.mp hp)] with y hy hv hn
  change j (H.f (T.fill y)) • T.direction (T.fill y) = y
  rw [hy.1,hy.2,hv,ray_recover hn]

def loose : B.LooseBall where
  f := T.fill
  smooth _ hx := T.smooth (mem_closedBall_zero_iff.mp hx)
  immersion _ hx := (lt_or_ge _ S.s).elim T.central_rank
    (fun h => T.shell_rank ⟨h,mem_closedBall_zero_iff.mp hx⟩)
  inj := T.inj
  image := T.image
  interior := T.into
  h := T.h
  rim := T.rim.mono fun _ hr _ => hr

end Strip

theorem single_ball (H : B.Height) (C : B.Collar)
    (hu : (points 3 H.f B.K).Subsingleton) : Nonempty B.LooseBall := by
  obtain ⟨P⟩ := H.center_exists
  obtain ⟨S⟩ := exists_start P
  obtain ⟨T⟩ := Strip.exists_strip S C hu
  exact ⟨T.loose⟩

end TwoLink.External.FibreBody.Height
