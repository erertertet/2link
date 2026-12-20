module

public import TwoLink.External.MorseCancelJoint
public import TwoLink.External.MorseCancelProduct
public import TwoLink.External.MorseCancelRay

/-!
# Realizing the square-coordinate derivatives by smooth motions

Inside the two active stripes their signed normal coordinates give
a chart. Scaling a nonzero coordinate in this chart realizes a
nonzero derivative of the corresponding squared radius.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Cancellation.Stripe.Joint

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a : ℝ}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 2) Y]

variable (B : Level 2 f a) (e : B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ Y)
  {T U : Stripe Y} {g : SquarePlane → Y} {δ : ℝ} (C : T.Joint U g δ)
  (F : ℝ → ℝ → ℝ → ℝ) {z : B.Space} {t : ℝ}

lemma vertical {G : B.Space × ℝ → ℝ}
    (h : ∃ r ≠ 0, HasDerivAt (fun s => G (z,s)) r t) : MotionSlope B G (z,t) := by
  obtain ⟨r,hr,hd⟩ := h
  let l : ℝ → B.Space × ℝ := fun s => (z,t+s)
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) (timeModel 2) ∞ l 0 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.add contMDiffAt_id)
  have he : HasDerivAt (fun s : ℝ => t+s) 1 0 := (hasDerivAt_id' _).const_add _
  have hh : HasDerivAt (fun x => G (z,x)) r (t+0) := by simpa using hd
  exact ⟨l,by simp [l],hs,_,mul_ne_zero hr one_ne_zero,hh.comp 0 he⟩

private lemma growth {w : E 1} {j : ℝ} {H : ℝ → ℝ} (h : HasDerivAt H j (‖w‖^2)) :
    HasDerivAt (fun s : ℝ => H (‖(1+s) • w‖^2)) (j * (2*‖w‖^2)) 0 := by
  have hh : HasDerivAt H j (‖(1+(0:ℝ)) • w‖^2) := by simpa using h
  exact hh.comp 0 (grow_deriv w)

include C

lemma horizontal (hx : T.square δ (e z) < 2*δ) (hv : U.square δ (e z) < 2*δ)
    (k : ℝ → SquarePlane) (hk : k 0 = T.axes U (e z)) (hs : ContDiffAt ℝ ∞ k 0)
    (h : ∃ j ≠ 0, HasDerivAt (fun s => F (‖(k s).1‖^2) (‖(k s).2‖^2) t) j 0) :
    MotionSlope B (fun q => F (T.square δ (e q.1)) (U.square δ (e q.1)) q.2) (z,t) := by
  have ht : (2:ℝ)*δ < 4*δ := by linarith [C.radius.positive]
  have hx' := (C.radius.square_small hx).2.1
  have hv' := (C.partner.square_small hv).2.1
  have hg : ContMDiffAt 𝓘(ℝ,SquarePlane) (𝓡 2) ∞ g (k 0) := by
    rw [hk]
    exact (C.good _ _ (hx'.trans ht) (hv'.trans ht)).1
  let l := fun s => (e.symm (g (k s)),t)
  have hl : ContMDiffAt 𝓘(ℝ,ℝ) (timeModel 2) ∞ l 0 :=
    ((e.symm.contMDiff _).comp 0 (hg.comp 0 hs.contMDiffAt)).prodMk contMDiffAt_const
  obtain ⟨j,hj,hd⟩ := h
  refine ⟨l,by simp only [l,hk,C.left _ hx hv,e.symm_apply_apply],hl,j,hj,
    hd.congr_of_eventuallyEq ?_⟩
  have he : Tendsto k (𝓝 0) (𝓝 (T.axes U (e z))) := hk ▸ hs.continuousAt.tendsto
  have h₁ := (continuousAt_fst.tendsto.comp he).norm.pow 2
  have h₂ := (continuousAt_snd.tendsto.comp he).norm.pow 2
  filter_upwards [h₁.eventually (gt_mem_nhds hx'),h₂.eventually (gt_mem_nhds hv')] with s ha hb
  simp only [comp_apply] at ha hb
  have hh := C.good (k s).1 (k s).2 (lt_trans ha ht) (lt_trans hb ht)
  have hT : T.read (g (k s)) = (k s).1 := congrArg Prod.fst hh.2.2.2
  have hU : U.read (g (k s)) = (k s).2 := congrArg Prod.snd hh.2.2.2
  dsimp only [comp_apply,l]
  rw [e.apply_symm_apply,square,square,ite_eq_left hh.2.1,ite_eq_left hh.2.2.1,hT,hU,
    sat_low C.radius.positive (le_of_lt ha),sat_low C.radius.positive (le_of_lt hb)]

lemma grow_first (hx : T.square δ (e z) < 2*δ) (hv : U.square δ (e z) < 2*δ)
    (hn : T.square δ (e z) ≠ 0)
    (h : ∃ j ≠ 0, HasDerivAt (fun s => F s (U.square δ (e z)) t) j (T.square δ (e z))) :
    MotionSlope B (fun q => F (T.square δ (e q.1)) (U.square δ (e q.1)) q.2) (z,t) := by
  refine C.horizontal B e F hx hv (fun s => ((1+s) • T.read (e z),U.read (e z)))
    (by simp [axes]) (((contDiffAt_const.add contDiffAt_id).smul contDiffAt_const).prodMk
      contDiffAt_const) ?_
  rw [(C.radius.square_small hx).2.2] at hn h
  rw [(C.partner.square_small hv).2.2] at h
  obtain ⟨j,hj,hd⟩ := h
  exact ⟨_,mul_ne_zero hj (mul_ne_zero two_ne_zero hn),
    growth (w := T.read (e z)) (H := (fun s => F s (‖U.read (e z)‖^2) t)) hd⟩

lemma grow_second (hx : T.square δ (e z) < 2*δ) (hv : U.square δ (e z) < 2*δ)
    (hn : U.square δ (e z) ≠ 0)
    (h : ∃ j ≠ 0, HasDerivAt (F (T.square δ (e z)) · t) j (U.square δ (e z))) :
    MotionSlope B (fun q => F (T.square δ (e q.1)) (U.square δ (e q.1)) q.2) (z,t) := by
  refine C.horizontal B e F hx hv (fun s => (T.read (e z),(1+s) • U.read (e z)))
    (by simp [axes]) (contDiffAt_const.prodMk
      ((contDiffAt_const.add contDiffAt_id).smul contDiffAt_const)) ?_
  rw [(C.partner.square_small hv).2.2] at hn h
  rw [(C.radius.square_small hx).2.2] at h
  obtain ⟨j,hj,hd⟩ := h
  exact ⟨_,mul_ne_zero hj (mul_ne_zero two_ne_zero hn),
    growth (w := U.read (e z)) (H := (fun s => F (‖T.read (e z)‖^2) s t)) hd⟩

end TwoLink.External.Morse.Cancellation.Stripe.Joint
