module

public import TwoLink.External.MorseFlowSide

/-!
# Relative regular band theorem

At a point of the wall, every intermediate point of the finite subdivision
remains on the wall. The resulting translation therefore agrees as a germ
with the prescribed model for the full time interval, in both directions.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {a b : ℝ} {S : Set X} {x : X} {t : ℝ}

namespace WallModel

variable {W : WallModel n f S a b} {T : Step n f (band f S a b)}

lemma Compatible.follows (H : W.Compatible T) (hs : IsClosed S)
    (hx : x ∈ wall f S a b) (ht : |t| < T.radius)
    (N : ℕ) (hr : ∀ k : ℕ, k ≤ N → f x + k*t ∈ Icc a b) :
    ContinuousAt (travel T.go N) (x,t) ∧
      travel T.go N =ᶠ[𝓝 (x,t)] fun z => W.lift.go (z.1,N*z.2) := by
  induction N with
  | zero =>
    refine ⟨continuousAt_fst,?_⟩
    filter_upwards [(W.open_set.preimage continuous_fst).eventually_mem (W.covers hx)] with z hz
    simp only [travel,iterate_zero_apply,Nat.cast_zero,zero_mul,W.lift.center _ hz]
  | succ k ih =>
    obtain ⟨hc,he⟩ := ih fun l hl => hr l (Nat.le_succ_of_le hl)
    have hk := hr k (Nat.le_succ _)
    have hK := W.stays x hx _ hk
    have h' : travel T.go k (x,t) = W.lift.go (x,k*t) := he.self_of_nhds
    let y := W.lift.go (x,k*t)
    have ht' : Tendsto (fun z => (travel T.go k z,z.2)) (𝓝 (x,t)) (𝓝 (y,t)) := by
      simpa only [h'] using (hc.prodMk continuousAt_snd).tendsto
    have hy : y ∈ band f S a b := ⟨hs.frontier_subset hK.1,hK.2⟩
    have ht₁ : Tendsto (fun z : X × ℝ => ((z.1,(k:ℝ)*z.2),z.2))
        (𝓝 (x,t)) (𝓝 ((x,(k:ℝ)*t),t)) :=
      ((continuous_fst.prodMk (continuous_const.mul continuous_snd)).prodMk
        continuous_snd).continuousAt
    have hkt : f x + k*t + t ∈ Icc a b := by
      simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using hr _ (le_refl _)
    constructor
    · have hu := (T.forward y hy t ht).smooth.continuousAt.tendsto.comp ht'
      have hu' : ContinuousAt (fun z => T.go (travel T.go k z,z.2)) (x,t) := by
        change Tendsto _ _ (𝓝 (T.go (travel T.go k (x,t),t)))
        rw [h']
        exact hu
      exact hu'.congr_of_eventuallyEq (Eventually.of_forall (travel_succ T.go k))
    filter_upwards [ht'.eventually (H.agrees _ hK t ht),he,
      ht₁.eventually (W.add x hx _ hk t hkt)] with z hz hh hu
    rw [travel_succ,hz,hh,Nat.cast_succ,add_mul,one_mul]
    exact hu

lemma Compatible.agrees_journey (H : W.Compatible T) (hs : IsClosed S)
    (N : ℕ) (hN : 0 < (N:ℝ)) (h : ∀ t : ℝ, |t| ≤ |b-a| → |(N:ℝ)⁻¹*t| < T.radius)
    (hx : x ∈ wall f S a b) (ht : f x + t ∈ Icc a b) :
    journey T.go N =ᶠ[𝓝 (x,t)] W.lift.go := by
  have hsmall : |(N:ℝ)⁻¹*t| < T.radius := by
    apply h
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [hx.2.1,hx.2.2,ht.1,ht.2]
  have hsub (k : ℕ) (hk : k ≤ N) : f x + k*((N:ℝ)⁻¹*t) ∈ Icc a b := by
    have he : f x + 1*t ∈ Icc a b := by rwa [one_mul]
    simpa using along_subdivision hN hk hx.2 he
  have hu : Continuous (fun z : X × ℝ => (z.1,(N:ℝ)⁻¹*z.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  filter_upwards [hu.continuousAt.eventually (H.follows hs hx hsmall N hsub).2] with z hz
  exact hz.trans (by rw [← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul])

variable (W)

def Matches (P : ProductOn n f S a b) : Prop :=
  ∀ x ∈ wall f S a b, ∀ t, f x + t ∈ Icc a b → P.go =ᶠ[𝓝 (x,t)] W.lift.go

variable {W} {P : ProductOn n f S a b}

lemma Matches.inverse (H : W.Matches P) (hs : IsClosed S)
    (hx : x ∈ wall f S a b) (ht : f x - t ∈ Icc a b) :
    P.back =ᶠ[𝓝 (x,t)] fun z => W.lift.go (z.1,-z.2) := by
  have h₀ : f x + -t ∈ Icc a b := by rwa [← sub_eq_add_neg]
  have h₁ : f x + -t + t ∈ Icc a b := by rw [neg_add_cancel_right]; exact hx.2
  have h₂ : x ∈ band f S a b := ⟨hs.frontier_subset hx.1,hx.2⟩
  have he := H _ hx (-t) h₀
  let y := W.lift.go (x,-t)
  have hy : y ∈ wall f S a b := W.stays _ hx _ h₀
  have hy' : y ∈ band f S a b := ⟨hs.frontier_subset hy.1,hy.2⟩
  have hv := (P.forward x h₂ _ h₀).1
  have hh : f y + t ∈ Icc a b := by
    have h : f (P.go (x,-t)) = f x + -t := by simpa using hv.height
    rw [he.self_of_nhds] at h
    rw [show f y = _ from h]
    exact h₁
  let u (z : X × ℝ) := (z.1,-z.2)
  have hu : Continuous u := continuous_fst.prodMk continuous_snd.neg
  have hv' : Tendsto (fun z => (W.lift.go (u z),z.2)) (𝓝 (x,t)) (𝓝 (y,t)) :=
    ((hv.smooth.continuousAt.congr_of_eventuallyEq he.symm).comp
      (f := u) hu.continuousAt).prodMk continuousAt_snd
  have hw : Tendsto (fun z => (u z,z.2)) (𝓝 (x,t)) (𝓝 ((x,-t),t)) :=
    (hu.prodMk continuous_snd).continuousAt
  filter_upwards [hv'.eventually (H y hy t hh),hv'.eventually (P.forward y hy' t hh).1,
    hw.eventually (W.add x hx _ h₀ t h₁),
    (W.open_set.preimage continuous_fst).eventually_mem (W.covers hx)] with z h h' h'' hz
  have hh' : P.go (W.lift.go (u z),z.2) = z.1 := by
    change W.lift.go (W.lift.go (u z),z.2) = W.lift.go (z.1,-z.2 + z.2) at h''
    exact h.trans (h''.trans (by rw [neg_add_cancel,W.lift.center _ hz]))
  have hc : P.back (P.go (W.lift.go (u z),z.2),z.2) = W.lift.go (u z) := h'.2.2
  rwa [hh'] at hc

end WallModel

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem relative_band (W : WallModel n f S a b) (hf : Smooth n f) (hs : IsClosed S)
    (hk : IsCompact (band f S a b)) (hr : ∀ x ∈ band f S a b, ¬ Critical n f x) :
    ∃ P : ProductOn n f S a b, W.Matches P := by
  obtain ⟨T,hT⟩ := W.step hf hs hk hr
  obtain ⟨P,N,hN,hsmall,hgo⟩ := hT.product
  refine ⟨P,fun x hx t ht => ?_⟩
  rw [hgo]
  exact hT.agrees_journey hs N hN hsmall hx ht

end TwoLink.External.Morse
