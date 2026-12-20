module

public import TwoLink.External.LevelWindow
public import TwoLink.External.ProductChange

/-!
# Normalized coordinates on the full regular band
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Window

open Set Function Filter Topology Manifold Metric Morse NormalForm
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (W : H.Window Y P)

def move (q : Y.Space × ℝ) : B.X := P.collar Y (q.1,W.δ*q.2)

lemma move_zero (x : Y.Space) : W.move (x,0) = Y.incl x := by
  rw [move,mul_zero,P.collar_zero]

lemma small {t : ℝ} (ht : |t| < 8) : |W.δ*t| < 8*W.δ := by
  rw [abs_mul,abs_of_pos W.pos,mul_comm]
  exact mul_lt_mul_of_pos_right ht W.pos

lemma move_local (q : Y.Space × ℝ) (hq : |q.2| < 8) :
    IsLocalDiffeomorphAt (timeModel 2) (𝓡 3) ∞ W.move q := by
  have hi := product_local (identity_local (𝓡 2) q.1)
    ((scale W.δ W.pos.ne').toDiffeomorph.isLocalDiffeomorph q.2)
  exact hi.comp _ _ (W.product (q.1,W.δ*q.2) (W.small hq)).1

lemma move_value (q : Y.Space × ℝ) (hq : |q.2| < 8) :
    H.f (W.move q) = c + W.δ*q.2 := (W.product (q.1,W.δ*q.2) (W.small hq)).2

lemma move_inj {q p : Y.Space × ℝ} (hq : |q.2| < 8) (hp : |p.2| < 8)
    (he : W.move q = W.move p) : q = p := by
  have hm (z : Y.Space × ℝ) (hz : |z.2| < 8) : (z.1,W.δ*z.2) ∈ univ ×ˢ ball 0 (8*W.δ) :=
    ⟨mem_univ _,by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using W.small hz⟩
  have h := W.inj (hm q hq) (hm p hp) he
  exact Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ W.pos.ne' (Prod.mk.inj h).2)

lemma move_full {x : B.X} (hx : |H.f x-c| < 8*W.δ) :
    ∃ q : Y.Space × ℝ, |q.2| < 8 ∧ W.move q = x := by
  obtain ⟨u,hu⟩ := W.full x hx
  refine ⟨(u,(H.f x-c)/W.δ),?_,?_⟩
  · change |(H.f x-c)/W.δ| < 8
    rw [abs_div,abs_of_pos W.pos,div_lt_iff₀ W.pos]
    exact hx
  change P.collar Y (u,W.δ*((H.f x-c)/W.δ)) = _
  rwa [mul_div_cancel₀ _ W.pos.ne']

lemma move_level {x : B.X} {t : ℝ} (ht : |t| < 8) (hx : H.f x = c + W.δ*t) :
    ∃ u : Y.Space, W.move (u,t) = x := by
  obtain ⟨u,hu⟩ := W.full x (by rw [hx,add_sub_cancel_left];exact W.small ht)
  rw [hx,add_sub_cancel_left] at hu
  exact ⟨u,hu⟩

lemma move_open {V : Set (Y.Space × ℝ)} (ho : IsOpen V) (hs : ∀ p ∈ V, |p.2| < 8) :
    IsOpen (W.move '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  have h := W.move_local p (hs p hp)
  have ht := (Change.of_local h).symm.tends
  filter_upwards [ht (ho.mem_nhds hp),h.localInverse_eventuallyEq_right] with y hy he
  exact ⟨_,hy,he⟩

end TwoLink.External.FibreBody.Height.Window
