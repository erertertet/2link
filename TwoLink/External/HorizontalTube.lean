module

public import TwoLink.External.LevelWindow
public import TwoLink.External.ProductChange
public import TwoLink.External.SpinFibre
public import TwoLink.External.SiteCritical

/-!
# A framed circle in a regular level

Use the horizontal coordinate in an annulus and the vertical height
difference as normal coordinates. Only the latter needs compression.
The scale in the annulus can have either sign.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Function Filter Topology Manifold Metric Morse SurgerySpace NormalForm
open scoped Topology Manifold ContDiff

namespace Spin

lemma plane_norm (v : E 2) : ‖plane v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

lemma rotation_norm (x : Sphere 1) (v : E 2) : ‖rotation x v‖ = ‖v‖ := by
  rw [← plane_norm,rotation,rotate_apply,norm_mul,unit_norm,one_mul,plane_norm]

lemma turn_norm (z : Patch 1 1) : ‖(turn z).2‖ = ‖z.2‖ := rotation_norm _ _

lemma im_le (v : E 2) : |(plane v).im| ≤ ‖v‖ := (Complex.abs_im_le_norm _).trans_eq (plane_norm _)

lemma re_le (v : E 2) : |(plane v).re| ≤ ‖v‖ := (Complex.abs_re_le_norm _).trans_eq (plane_norm _)

def axes (s : ℝ) (hs : s ≠ 0) : E 2 ≃L[ℝ] ℝ × ℝ :=
  (plane.trans Complex.equivRealProdCLM).trans ((scale s hs).prodCongr (.refl ℝ ℝ))

abbrev planeModel := Curve.Tube.model.prod 𝓘(ℝ,ℝ)

def axesDiffeo (s : ℝ) (hs : s ≠ 0) :
    E 2 ≃ₘ^∞⟮𝓡 2,𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)⟯ ℝ × ℝ where
  toEquiv := (axes s hs).toEquiv
  contMDiff_toFun := (contMDiff_prod_iff _).mpr ((contMDiff_prod_module_iff _).mp
    (axes s hs).contDiff.contMDiff)
  contMDiff_invFun := (axes s hs).symm.contDiff.contMDiff.comp
    (contMDiff_fst.prodMk_space contMDiff_snd)

def split (s : ℝ) (hs : s ≠ 0) :
    Patch 1 1 ≃ₘ^∞⟮Model 1 1,planeModel⟯ (Sphere 1 × ℝ) × ℝ where
  toFun z := ((z.1,(axes s hs z.2).1),(axes s hs z.2).2)
  invFun z := (z.1.1,(axes s hs).symm (z.1.2,z.2))
  left_inv z := Prod.ext rfl ((axes s hs).symm_apply_apply z.2)
  right_inv z := by
    dsimp
    rw [(axes s hs).apply_symm_apply]
  contMDiff_toFun := by
    have hu : ContMDiff (Model 1 1) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) ∞
        (fun z : Patch 1 1 => axes s hs z.2) :=
      (axesDiffeo s hs).contMDiff_toFun.comp contMDiff_snd
    exact (contMDiff_fst.prodMk hu.fst).prodMk hu.snd
  contMDiff_invFun := contMDiff_fst.fst.prodMk
    ((axes s hs).symm.contDiff.contMDiff.comp (contMDiff_fst.snd.prodMk_space contMDiff_snd))

lemma split_apply (s : ℝ) (hs : s ≠ 0) (z : Patch 1 1) :
    split s hs z = ((z.1,s*(plane z.2).re),(plane z.2).im) := rfl

end Spin

namespace FibreBody.Height

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} (H : B.Height) {c : ℝ} (Y : Level 2 H.f c) (P : EndShift 3 H.f c)

structure Horizontal where
  W : H.Window Y P
  Z : Curve.Tube Y.Space
  smooth : Z.Smooth
  s : ℝ
  nonzero : s ≠ 0

namespace Horizontal

variable {H Y P} (T : H.Horizontal Y P)

def time (t : ℝ) := T.W.δ * Shrink.compress 3 t

lemma time_small (t : ℝ) : |T.time t| < 6*T.W.δ := by
  rw [time,abs_mul,abs_of_pos T.W.pos,mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith [Shrink.bound (by norm_num : (0:ℝ) < 3) t]) T.W.pos

lemma time_near {t : ℝ} (ht : |t| ≤ 3) : T.time t = T.W.δ*t := by
  rw [time,Shrink.near (by norm_num : (0:ℝ) < 3) _ ht]

lemma time_strict : StrictMono T.time :=
  fun _ _ h => mul_lt_mul_of_pos_left (Shrink.strict (by norm_num : (0:ℝ) < 3) h) T.W.pos

lemma time_local : IsLocalDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ T.time := fun t =>
  (Shrink.local_compress (by norm_num : (0:ℝ) < 3) t).comp _ _
    ((scale T.W.δ T.W.pos.ne').toDiffeomorph.isLocalDiffeomorph _)

def place : Patch 1 1 → Y.Space × ℝ :=
  Prod.map T.Z.map T.time ∘ Spin.split T.s T.nonzero

lemma place_eq (z : Patch 1 1) : T.place z =
    (T.Z.map (z.1,T.s*(Spin.plane z.2).re),T.time (Spin.plane z.2).im) := rfl

lemma place_local : IsLocalDiffeomorph (Model 1 1) (timeModel 2) ∞ T.place := fun z =>
  ((Spin.split T.s T.nonzero).isLocalDiffeomorph z).comp _ _
    (product_local (T.smooth _) (T.time_local _))

lemma place_small (z : Patch 1 1) : |(T.place z).2| < 8*T.W.δ := by
  rw [place_eq]
  exact (T.time_small _).trans (by linarith [T.W.pos])

lemma place_mem (z : Patch 1 1) : T.place z ∈ (univ : Set Y.Space) ×ˢ ball 0 (8*T.W.δ) :=
  ⟨mem_univ _,by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using T.place_small z⟩

def map : Patch 1 1 → B.X := P.collar Y ∘ T.place

lemma injective : Injective T.map := by
  intro x y he
  have h := T.W.inj (T.place_mem x) (T.place_mem y) he
  exact (Spin.split T.s T.nonzero).injective
    ((T.Z.emb.injective.prodMap T.time_strict.injective) h)

lemma map_local : IsLocalDiffeomorph (Model 1 1) (𝓡 3) ∞ T.map := fun z =>
  (T.place_local z).comp _ _ (T.W.product _ (T.place_small z)).1

lemma map_height (z : Patch 1 1) : H.f (T.map z) = c + T.time (Spin.plane z.2).im :=
  (T.W.product _ (T.place_small z)).2

lemma map_inside : closure (range T.map) ⊆ _root_.interior B.K := by
  have hu : range T.map ⊆ H.f ⁻¹' Iic (c + 6*T.W.δ) := by
    rintro _ ⟨z,rfl⟩
    rw [mem_preimage,mem_Iic,T.map_height]
    exact add_le_add_right (le_trans (le_abs_self _) (T.time_small _).le) _
  intro x hx
  have h : H.f x ≤ c + 6*T.W.δ :=
    closure_minimal hu (isClosed_Iic.preimage H.smooth.continuous) hx
  exact (H.interior x).mpr (by linarith [T.W.hi,T.W.pos])

lemma embedding : IsSmoothEmbedding (Model 1 1) (𝓡 3) ∞ T.map := by
  have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := T.map_local
  refine ⟨immersion_of_pointwise fun z => ?_,
    (IsOpenEmbedding.of_continuous_injective_isOpenMap h.contMDiff.continuous T.injective
      h.isOpenMap).isEmbedding⟩
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall h.contMDiff)
    (IsDiffImmersionAt.of_injective_of_finiteDimensional
      ((h z).mfderivToContinuousLinearEquiv (by simp)).injective) ?_
  · simp [ModelWithCorners.IsInteriorPoint,Model]
  · simp [ModelWithCorners.IsInteriorPoint]
  intro D hd
  exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,hd]),by simp⟩

def site : B.Site where
  t := neighborhood rfl T.embedding
  smooth := T.embedding
  inside := T.map_inside

lemma near (z : Patch 1 1) (hz : ‖z.2‖ ≤ 3) :
    H.f (T.site.t.map z) = c + T.W.δ*(Spin.plane z.2).im :=
  (T.map_height _).trans (congrArg (c+·) (T.time_near ((Spin.im_le _).trans hz)))

lemma clear (z : Patch 1 1) : ¬Critical 3 H.f (T.site.t.map z) := by
  apply T.W.clear
  change |H.f (T.map z) - c| < _
  rw [T.map_height,add_sub_cancel_left]
  exact T.place_small z

end Horizontal
end FibreBody.Height
end TwoLink.External
