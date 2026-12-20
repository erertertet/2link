module

public import TwoLink.External.MorseCritical

/-!
# Smooth families of height shifts near time zero

To combine two shifts, ask the second one to correct the height error
left by the first. The correction is the identity wherever the first
shift already has the required height. In particular, compact sets can
be handled by finitely many patches without changing prescribed germs.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

abbrev timeModel (n : ℕ) := (𝓡 n).prod 𝓘(ℝ,ℝ)

structure Shift (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] where
  go : X × ℝ → X
  center : ∀ x, go (x,0) = x
  smooth : ∀ x, ∀ᶠ q in 𝓝 (x,(0 : ℝ)), ContMDiffAt (timeModel n) (𝓡 n) ∞ go q

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {K : Set X} {f : X → ℝ} {x : X}

namespace Shift

def still (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] : Shift n X :=
  ⟨Prod.fst,fun _ => rfl,fun _ => Eventually.of_forall fun _ => contMDiffAt_fst⟩

variable (F : Shift n X)

def exactSet (f : X → ℝ) : Set X :=
  {x | ∀ᶠ q in 𝓝 (x,(0:ℝ)), f (F.go q) = f q.1 + q.2}

lemma open_exact (f : X → ℝ) : IsOpen (F.exactSet f) :=
  isOpen_setOfPred_eventually_nhds.preimage (continuous_id.prodMk continuous_const)

def residual (f : X → ℝ) (q : X × ℝ) := (F.go q,f q.1 + q.2 - f (F.go q))

lemma residual_zero (f : X → ℝ) (x : X) : F.residual f (x,0) = (x,0) := by
  simp [residual,F.center]

lemma residual_smooth (hf : Smooth n f) (x : X) :
    ∀ᶠ q in 𝓝 (x,(0:ℝ)), ContMDiffAt (timeModel n) (timeModel n) ∞ (F.residual f) q := by
  filter_upwards [F.smooth x] with q hq
  have h₁ : ContMDiffAt (timeModel n) 𝓘(ℝ,ℝ) ∞ (fun q => f q.1) q :=
    (hf _).comp q contMDiffAt_fst
  exact hq.prodMk ((h₁.add contMDiffAt_snd).sub ((hf _).comp q hq))

lemma residual_tendsto (hf : Smooth n f) (x : X) :
    Tendsto (F.residual f) (𝓝 (x,0)) (𝓝 (x,0)) := by
  simpa only [F.residual_zero] using
    (F.residual_smooth hf x).self_of_nhds.continuousAt.tendsto

variable (G : Shift n X)

def correct (hf : Smooth n f) : Shift n X where
  go := G.go ∘ F.residual f
  center x := by rw [comp_apply,F.residual_zero,G.center]
  smooth x := by
    filter_upwards [F.residual_smooth hf x,
      (F.residual_tendsto hf x).eventually (G.smooth x)] with q hq hq'
    exact hq'.comp q hq

lemma correct_eq (hf : Smooth n f) (hx : x ∈ F.exactSet f) :
    (F.correct G hf).go =ᶠ[𝓝 (x,(0:ℝ))] F.go := by
  filter_upwards [hx] with q hq
  change G.go (F.go q,f q.1 + q.2 - f (F.go q)) = F.go q
  rw [hq,sub_self,G.center]

lemma correct_exact (hf : Smooth n f) :
    F.exactSet f ∪ G.exactSet f ⊆ (F.correct G hf).exactSet f := by
  intro x hx
  rcases hx with h|h
  · filter_upwards [h,F.correct_eq G hf h] with q hq hq'
    exact (congrArg f hq').trans hq
  filter_upwards [(F.residual_tendsto hf x).eventually h] with q hq
  exact hq.trans (add_sub_cancel _ _)

theorem correct_finite (hf : Smooth n f) (s : Finset (Shift n X)) :
    ∃ G : Shift n X, (⋃ H ∈ s, H.exactSet f) ⊆ G.exactSet f ∧
      F.exactSet f ⊆ G.exactSet f ∧
      ∀ x ∈ F.exactSet f, G.go =ᶠ[𝓝 (x,(0:ℝ))] F.go := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,by simp,Subset.rfl,fun _ _ => EventuallyEq.rfl⟩
  | @insert H s _ ih =>
    obtain ⟨G,hG,hG',he⟩ := ih
    have hc := G.correct_exact H hf
    refine ⟨G.correct H hf,?_,fun _ h => hc (Or.inl (hG' h)),?_⟩
    · rw [Finset.set_biUnion_insert]
      exact union_subset (fun _ h => hc (Or.inr h)) fun _ h => hc (Or.inl (hG h))
    exact fun x hx => (G.correct_eq H hf (hG' hx)).trans (he _ hx)

theorem correct_compact (hf : Smooth n f) (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ G : Shift n X, x ∈ G.exactSet f) :
    ∃ G : Shift n X, K ⊆ G.exactSet f ∧ ∀ x ∈ F.exactSet f, G.go =ᶠ[𝓝 (x,(0:ℝ))] F.go := by
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun G : Shift n X => G.exactSet f)
    (fun G => G.open_exact f) (fun x hx => mem_iUnion.mpr (h x hx))
  obtain ⟨G,hG,_,he⟩ := F.correct_finite hf s
  exact ⟨G,hs.trans hG,he⟩

end Shift

end TwoLink.External.Morse
