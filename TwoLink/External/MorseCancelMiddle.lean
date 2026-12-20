module

public import TwoLink.External.MorseCancelBridgeSmooth
public import TwoLink.External.MorseCancelBridgeSlope
public import TwoLink.External.MorseCancelGlow
public import TwoLink.External.MorseCancelProduct

/-!
# A smooth interpolating height on the intervening regular product
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable (A : Stage f 0 3) (D : Stage f 1 2) (e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space)
  (p : Sphere 0) {z : A.B.Space} {w : E 2} {δ : ℝ}
variable (W : Window (f A.x-A.d) (f A.x+A.d) (f D.x-D.d) (f D.x+D.d)) {t : ℝ}

open scoped Classical

def weightSq (z : A.B.Space) := ‖A.disk D e z‖^2

def middleHeight (δ : ℝ) (q : A.B.Space × ℝ) :=
  if q.1 ∈ A.home
  then W.bridge (A.light D e δ q.1) (A.cosine D e p q.1) (A.weightSq D e q.1) q.2
  else W.outer (A.light D e δ q.1) (A.weightSq D e q.1) q.2

lemma mid_zero (h : A.light D e δ z = 0) (t : ℝ) :
    A.middleHeight D e p W δ (z,t) = if z ∈ A.home then W.profile t else t := by
  simp [middleHeight,h,Window.bridge,Window.outer]

lemma middle_inside (hz : z ∈ A.home) (δ t : ℝ) :
    A.middleHeight D e p W δ =ᶠ[𝓝 (z,t)] fun q =>
      W.bridge (A.light D e δ q.1) (A.cosine D e p q.1) (A.weightSq D e q.1) q.2 :=
  ((continuousAt_fst (p := (z,t))).eventually (A.home_open.eventually_mem hz)).mono
    (fun _ h => ite_eq_left h)

lemma middle_outside [T2Space X] (hz : z ∉ A.home) (δ t : ℝ) :
    A.middleHeight D e p W δ =ᶠ[𝓝 (z,t)] fun q =>
      W.outer (A.light D e δ q.1) (A.weightSq D e q.1) q.2 :=
  ((continuousAt_fst (p := (z,t))).eventually (A.home_closed.isOpen_compl.eventually_mem hz)).mono
    (fun _ h => ite_eq_right h)

lemma weight_nonneg (z : A.B.Space) : 0 ≤ A.weightSq D e z := sq_nonneg _

lemma weight_smooth (h : A.foot D e z ∈ D.box) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (A.weightSq D e) z :=
  (contDiff_id.norm_sq ℝ).contDiffAt.contMDiffAt.comp _ (A.disk_smooth D e (D.box_source h))

lemma cosine_mem (z : A.B.Space) : A.cosine D e p z ∈ Icc (-1) 1 :=
  pole_bound _ _

namespace Caps

variable {A : Stage f 0 3} {D : Stage f 1 2} {e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space}
  {p : Sphere 0} {z : A.B.Space} {w : E 2} {δ : ℝ}
variable (W : Window (f A.x-A.d) (f A.x+A.d) (f D.x-D.d) (f D.x+D.d)) {t : ℝ}

variable (C : A.Caps D e p δ)
include C

lemma weight_bound (h : 0 < A.light D e δ z) : A.weightSq D e z ∈ Icc 0 D.d :=
  ⟨A.weight_nonneg D e _,by unfold weightSq; linarith [(C.active h).2,C.small,C.pos]⟩

lemma middle_range (z : A.B.Space) (ht : t ∈ Icc (f A.x+A.d) (f D.x-D.d)) :
    A.middleHeight D e p W δ (z,t) ∈ Icc (f A.x-A.d) (f D.x+D.d) := by
  apply Icc_subset_Icc W.ua.le W.bv.le
  have hh := A.light_bound D e δ z
  rcases hh.1.eq_or_lt with h|h
  · rw [A.mid_zero D e p W h.symm]
    split
    · exact W.profile_range ⟨W.ua.le.trans ht.1,ht.2⟩
    exact ht
  unfold middleHeight
  split
  · exact W.bridge_range ht hh (A.cosine_mem D e p _) (C.weight_bound h)
  exact W.outer_range ht hh (C.weight_bound h)

set_option maxHeartbeats 300000 in
lemma middle_smooth [T2Space X] (z : A.B.Space)
    (ht : t ∈ Icc (f A.x+A.d) (f D.x-D.d)) :
    ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞ (A.middleHeight D e p W δ) (z,t) := by
  have hy : ContMDiffAt (timeModel 2) (𝓡 2) ∞ Prod.fst (z,t) := contMDiffAt_fst
  have hx : ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞ Prod.snd (z,t) := contMDiffAt_snd
  by_cases hb : A.foot D e z ∈ D.box
  · have hs : ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞
        (fun q : A.B.Space × ℝ => A.light D e δ q.1) (z,t) := (C.light_smooth _).comp (f := Prod.fst) (z,t) hy
    have hw : ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞
        (fun q : A.B.Space × ℝ => A.weightSq D e q.1) (z,t) := (A.weight_smooth D e hb).comp (f := Prod.fst) (z,t) hy
    by_cases hz : z ∈ A.home
    · have hc : ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞
          (fun q : A.B.Space × ℝ => A.cosine D e p q.1) (z,t) :=
        (A.cosine_smooth D e p hz).comp (f := Prod.fst) (z,t) hy
      have he := A.middle_inside D e p W hz δ t
      have h := W.bridge_smooth hs hc hw hx ht (A.weight_nonneg D e z)
      exact h.congr_of_eventuallyEq he
    have he := A.middle_outside D e p W hz δ t
    have h := W.outer_smooth hs hw hx ht (A.weight_nonneg D e z)
    exact h.congr_of_eventuallyEq he
  have ho := hy.continuousAt.eventually (C.light_off hb)
  by_cases hz : z ∈ A.home
  · apply (W.profile_smooth.contDiffAt.contMDiffAt.comp (z,t) hx).congr_of_eventuallyEq
    filter_upwards [ho,A.middle_inside D e p W hz δ t] with q hq hq'
    rw [hq',Window.bridge,hq,mix_left,comp_apply]
  apply hx.congr_of_eventuallyEq
  filter_upwards [ho,A.middle_outside D e p W hz δ t] with q hq hq'
  rw [hq',Window.outer,hq,zero_mul,mix_left]

end Caps
end Stage
end TwoLink.External.Morse
