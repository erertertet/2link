module

public import TwoLink.External.InnerBall
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Extending small deformations of a disk

A smooth perturbation of the identity with uniformly small first derivative
is a global diffeomorphism. A cutoff in source coordinates makes a local
change of charts into such a perturbation. The perturbation is zero away
from a compact subset of the open unit ball.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar

open scoped ContDiff Topology NNReal
open Function Set Filter Metric

namespace AmbientMotion

variable {n : ℕ}

def identity : AmbientMotion n where
  map := Equiv.refl _
  smooth := contDiff_id
  inverse := contDiff_id
  fixed := ⟨0,zero_lt_one,fun _ _ => rfl⟩

def symm (A : AmbientMotion n) : AmbientMotion n where
  map := A.map.symm
  smooth := A.inverse
  inverse := A.smooth
  fixed := by
    obtain ⟨r,hr,h⟩ := A.fixed
    refine ⟨r,hr,fun x hx => A.map.injective ?_⟩
    rw [A.map.apply_symm_apply,h x hx]

def trans (A B : AmbientMotion n) : AmbientMotion n where
  map := A.map.trans B.map
  smooth := B.smooth.comp A.smooth
  inverse := A.inverse.comp B.inverse
  fixed := by
    obtain ⟨a,ha,h⟩ := A.fixed
    obtain ⟨b,hb,k⟩ := B.fixed
    refine ⟨max a b,max_lt ha hb,fun x hx => ?_⟩
    rw [Equiv.trans_apply,h _ ((le_max_left _ _).trans hx),k _ ((le_max_right _ _).trans hx)]

end AmbientMotion

namespace Disk

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {f g : V → V} {x : V}

/-- Convert a pointwise injective square derivative into an equivalence. -/
lemma equiv_derivative (hf : ContDiffAt ℝ ∞ f x) (hi : Injective (fderiv ℝ f x)) :
    ∃ A : V ≃L[ℝ] V, HasFDerivAt f (A : V →L[ℝ] V) x :=
  ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap hi).toContinuousLinearEquiv,
    (hf.differentiableAt (by simp)).hasFDerivAt⟩

/-- A left inverse near a nonsingular point is smooth at the image. -/
lemma smooth_inverse (hf : ContDiffAt ℝ ∞ f x) (hi : Injective (fderiv ℝ f x))
    (hg : ∀ᶠ y in 𝓝 x, g (f y) = y) : ContDiffAt ℝ ∞ g (f x) := by
  obtain ⟨A,ha⟩ := equiv_derivative hf hi
  have hs := hf.hasStrictFDerivAt ha (by simp)
  refine (hf.to_localInverse ha (by simp)).congr_of_eventuallyEq ?_
  rw [← hs.map_nhds_eq_of_equiv]
  exact eventually_map.mpr ((hg.and (hs.eventually_left_inverse)).mono
    (fun y hy => hy.1.trans hy.2.symm))

variable {n : ℕ}

/-- Use an explicit first-order tolerance, fixed independently of the disk. -/
lemma small_change [NeZero n] (u : E n → E n) (hu : ContDiff ℝ ∞ u)
    (h : ∀ x, ‖fderiv ℝ u x - ContinuousLinearMap.id ℝ (E n)‖ < 1/2)
    (support : ∃ a : ℝ, a < 1 ∧ ∀ x, a ≤ ‖x‖ → u x = x) :
    ∃ F : AmbientMotion n, (F.map : E n → E n) = u := by
  let I := ContinuousLinearEquiv.refl ℝ (E n)
  have approx : ApproximatesLinearOn u (I : E n →L[ℝ] E n) univ (1/2) := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => hu.differentiable (by simp) z)
      (fun z _ => ?_) convex_univ hy hx
    simpa [I] using (h z).le
  have c : Subsingleton (E n) ∨ (1/2 : ℝ≥0) < ‖(I.symm : E n →L[ℝ] E n)‖₊⁻¹ := by
    right
    change _ < ‖ContinuousLinearMap.id ℝ (E n)‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one]
    norm_num
  let e := approx.toHomeomorph u c
  have he (x : E n) : Injective (fderiv ℝ u x) := by
    intro v w hv
    by_contra hn
    have hs := (fderiv ℝ u x - ContinuousLinearMap.id ℝ (E n)).le_opNorm (v-w)
    change ‖fderiv ℝ u x (v-w) - (v-w)‖ ≤ _ at hs
    rw [map_sub,hv,
      sub_self,zero_sub,norm_neg] at hs
    exact hs.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
      ((h x).trans (by norm_num)))
  refine ⟨⟨e.toEquiv,hu,?_,support⟩,rfl⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact smooth_inverse (hu.contDiffAt (x := x)) (he x) (Eventually.of_forall e.left_inv)


omit [FiniteDimensional ℝ V] in
/-- Continuity of partial derivatives, including joint dependence on
the parameter. -/
lemma partial_continuous {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → V → V} {s : P} (hu : ContDiffAt ℝ ∞ (uncurry u) (s,x)) :
    ContinuousAt (fun q : P × V => fderiv ℝ (u q.1) q.2) (s,x) := by
  have he : ContDiffAt ℝ ∞ (uncurry (fun q : P × V => u q.1)) ((s,x),x) := by
    let r (p : (P × V) × V) := (p.1.1,p.2)
    have hc : ContDiffAt ℝ ∞ r ((s,x),x) := by unfold r; fun_prop
    exact ContDiffAt.comp (f := r) ((s,x),x) hu hc
  exact (he.fderiv (m := 0) contDiffAt_snd (by simp)).continuousAt

/-- Uniform smallness of a compactly supported perturbation for all
parameters sufficiently close to the identity slice. -/
lemma small_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → E n → E n} {K : Set (E n)} {s : P} (hk : IsCompact K)
    (hid : u s = id) (hs : ∀ x, ContDiffAt ℝ ∞ (uncurry u) (s,x))
    (fixed : ∀ t x, x ∉ K → u t x = x) :
    ∀ᶠ t in 𝓝 s, ∀ x, ‖fderiv ℝ (u t) x - ContinuousLinearMap.id ℝ (E n)‖ < 1/2 := by
  let U := {p : P × E n | ‖fderiv ℝ (u p.1) p.2 - ContinuousLinearMap.id ℝ (E n)‖ < 1/2}
  have h : {s} ×ˢ K ⊆ interior U := by
    rintro ⟨t,y⟩ ⟨rfl : t = s,_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hc := ((partial_continuous (hs y)).sub
      (continuousAt_const (y := ContinuousLinearMap.id ℝ (E n)))).norm
    exact hc.preimage_mem_nhds (Iio_mem_nhds (by simp [hid]))
  obtain ⟨a,b,ha,_,as',bs,hb⟩ := generalized_tube_lemma isCompact_singleton hk
    isOpen_interior h
  filter_upwards [ha.mem_nhds (as' (mem_singleton s))] with t ht
  intro y
  by_cases hy : y ∈ K
  · exact interior_subset (hb (show (t,y) ∈ a ×ˢ b from ⟨ht, bs hy⟩))
  have he : u t =ᶠ[𝓝 y] id :=
    (hk.isClosed.isOpen_compl.eventually_mem hy).mono fun z hz => fixed t z hz
  rw [he.fderiv_eq,fderiv_id]
  simp

lemma fixed_outer {K : Set (E n)} (h : IsCompact K) (hb : K ⊆ ball 0 1) :
    ∃ a : ℝ, a < 1 ∧ ∀ y, a ≤ ‖y‖ → y ∉ K := by
  rcases K.eq_empty_or_nonempty with he | hn
  · exact ⟨0,zero_lt_one,fun _ _ => by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := h.exists_isMaxOn hn continuous_norm.continuousOn
  have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hb hx
  obtain ⟨a,ha,ha'⟩ := exists_between hx'
  exact ⟨a,ha',fun y hy h' => ha.not_ge (hy.trans (hm h'))⟩


/-- A nearby member of a smooth family agrees with the initial member
up to an ambient diffeomorphism on a closed subball. Only the initial
member has to be an embedding on the open ball. -/
theorem local_step [NeZero n] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → E n → E n} {S : Set P} {s : P} (hs : s ∈ S)
    {a R : ℝ} (ha : 0 < a) (hr : a < R)
    (hf : ∀ t ∈ S, ∀ x ∈ ball (0 : E n) R, ContDiffAt ℝ ∞ (uncurry F) (t,x))
    (hi : InjOn (F s) (ball 0 R)) (hd : ∀ x ∈ ball (0 : E n) R, Injective (fderiv ℝ (F s) x))
    (hm : MapsTo (F s) (ball 0 R) (ball 0 1)) :
    ∀ᶠ t in 𝓝[S] s, ∃ A : AmbientMotion n, ∀ x ∈ closedBall (0 : E n) a, A.map (F s x) = F t x := by
  classical
  obtain ⟨b,hab,hb⟩ := exists_between hr
  let φ : ContDiffBump (0 : E n) := ⟨a,b,ha,hab⟩
  let U := ball (0 : E n) R
  let g := invFunOn (F s) U
  have hl : LeftInvOn g (F s) U := hi.leftInvOn_invFunOn
  have hsf (x : E n) (hx : x ∈ U) : ContDiffAt ℝ ∞ (F s) x :=
    (hf s hs x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hg (x : E n) (hx : x ∈ U) : ContDiffAt ℝ ∞ g (F s x) :=
    smooth_inverse (hsf x hx) (hd x hx)
      ((isOpen_ball.eventually_mem hx).mono fun _ h => hl h)
  have ho : IsOpen (F s '' U) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hA⟩ := equiv_derivative (hsf x hx) (hd x hx)
    rw [← ((hsf x hx).hasStrictFDerivAt hA (by simp)).map_nhds_eq_of_equiv]
    exact image_mem_map (isOpen_ball.mem_nhds hx)
  let K := F s '' closedBall 0 b
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn fun x hx =>
      (hsf x (closedBall_subset_ball hb hx)).continuousAt.continuousWithinAt
  have hk' : K ⊆ ball 0 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hm (closedBall_subset_ball hb hx)
  let u (t : P) (y : E n) :=
    if y ∈ F s '' U then y + φ (g y) • (F t (g y) - y) else y
  have fixed (t : P) (y : E n) (hy : y ∉ K) : u t y = y := by
    unfold u
    split
    · next h =>
      obtain ⟨x,hx,rfl⟩ := h
      have hn : x ∉ closedBall 0 b := fun h => hy ⟨x,h,rfl⟩
      have he : b ≤ dist x 0 := (not_le.mp (mt mem_closedBall.mpr hn)).le
      rw [hl hx,φ.zero_of_le_dist he,zero_smul,add_zero]
    · rfl
  have hid : u s = id := by
    ext1 y
    unfold u
    split
    · next h =>
      obtain ⟨x,hx,rfl⟩ := h
      rw [hl hx,sub_self,smul_zero,add_zero]
      rfl
    · rfl
  have hc (t : P) (ht : t ∈ S) (y : E n) : ContDiffAt ℝ ∞ (uncurry u) (t,y) := by
    by_cases h : y ∈ F s '' U
    · obtain ⟨x,hx,rfl⟩ := h
      have hq : ContDiffAt ℝ ∞ (fun p : P × E n => g p.2) (t,F s x) :=
        ContDiffAt.comp (f := Prod.snd) (g := g) (t,F s x) (hg x hx) contDiffAt_snd
      have hft : ContDiffAt ℝ ∞ (uncurry F) (t,g (F s x)) := by
        rw [hl hx]
        exact hf t ht x hx
      have hcomp : ContDiffAt ℝ ∞ (fun p : P × E n => F p.1 (g p.2)) (t,F s x) :=
        ContDiffAt.comp (f := fun p : P × E n => (p.1,g p.2)) (g := uncurry F) (t,F s x)
          hft (contDiffAt_fst.prodMk hq)
      apply (contDiffAt_snd.add ((φ.contDiff.contDiffAt.comp _ hq).smul
        (hcomp.sub contDiffAt_snd))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (ho.mem_nhds (mem_image_of_mem (F s) hx))] with p hp
      exact ite_eq_left hp
    have hkx : y ∉ K := fun h' => h (image_mono (closedBall_subset_ball hb) h')
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hk.isClosed.isOpen_compl.mem_nhds hkx)] with p hp
    exact fixed p.1 p.2 hp
  obtain ⟨c,hc',hout⟩ := fixed_outer hk hk'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (small_family hk hid (hc s hs) fixed),
    self_mem_nhdsWithin] with t ht ht'
  have hct : ContDiff ℝ ∞ (u t) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (hc t ht' y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨A,hA⟩ := small_change _ hct ht ⟨c,hc',fun y hy => fixed t y (hout y hy)⟩
  refine ⟨A,fun x hx => ?_⟩
  have hx' : x ∈ U := closedBall_subset_ball hr hx
  rw [hA]
  simp only [u,ite_eq_left (mem_image_of_mem (F s) hx'),hl hx',
    φ.one_of_mem_closedBall hx,one_smul,add_sub_cancel]

end Disk
end TwoLink.External.Polar
