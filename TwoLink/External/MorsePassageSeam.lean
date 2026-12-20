module

public import TwoLink.External.MorsePassageProject

/-!
# Agreement of the two product descriptions near a common level
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  [IsManifold (𝓡 (n+1)) ∞ X] {f : X → ℝ} {a b c : ℝ}
  {A : Level n f a} {B : Level n f b} {C : Level n f c}
  {L : EndShift (n+1) f a} {R : EndShift (n+1) f b} {S : EndShift (n+1) f c}

namespace Passage

variable (P : Passage A B L R) (Q : Passage B C R S) {x : X}

def via (q : A.Space × ℝ) : B.Space × ℝ := (P.e q.1,q.2)

lemma via_smooth : ContMDiff (timeModel n) (timeModel n) ∞ P.via :=
  (P.e.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

def upperGo := Q.go ∘ P.via

def upperBack := Q.retarget A (fun q => P.e.symm q.1)

lemma upper_forward (u : A.Space) {t : ℝ} (ht : t ∈ Icc b c) :
    ∀ᶠ q in 𝓝 (u,t), ContMDiffAt (timeModel n) (𝓡 (n+1)) ∞ (P.upperGo Q) q ∧
      f (P.upperGo Q q) = q.2 ∧ P.upperBack Q (P.upperGo Q q) = A.incl q.1 := by
  have h := P.via_smooth.continuous.continuousAt (x := (u,t))
  filter_upwards [h.eventually (Q.forward (P.e u) _ ht)] with q hq
  refine ⟨hq.1.comp q (P.via_smooth q),hq.2.1,?_⟩
  have he : Q.back (P.upperGo Q q) = B.incl (P.e q.1) := hq.2.2
  rw [upperBack,Q.retarget_eq _ _ he,P.e.symm_apply_apply]

lemma upper_reverse (hx : f x ∈ Icc b c) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ (P.upperBack Q) z ∧
      ∃ u : A.Space, P.upperBack Q z = A.incl u ∧ P.upperGo Q (u,f z) = z := by
  obtain ⟨v,_,_⟩ := Q.coordinates hx
  have hs := (Q.reverse _ hx).eventually_nhds
  filter_upwards [hs] with z hz
  obtain ⟨w,hw,hw'⟩ := hz.self_of_nhds.2
  refine ⟨?_,P.e.symm w,Q.retarget_eq _ _ hw,?_⟩
  · have h' : ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ (Q.read v) z := by
      apply B.lift_smooth
      apply hz.self_of_nhds.1.congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      obtain ⟨w,hw,_⟩ := hy.2
      rw [comp_apply,Q.read_eq _ hw,hw]
    have hu := (P.e.symm.contMDiff _).comp z h'
    apply ((A.incl_smooth _).comp z hu).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    obtain ⟨w,hw,_⟩ := hy.2
    simp only [upperBack,Q.retarget_eq _ _ hw,comp_apply,Q.read_eq _ hw]
  change Q.go (P.e (P.e.symm w),f z) = z
  rwa [P.e.apply_symm_apply]

lemma seam_go (u : A.Space) : P.go =ᶠ[𝓝 (u,b)] P.upperGo Q := by
  have h := P.via_smooth.continuous.continuousAt (x := (u,b))
  filter_upwards [P.finish u,h.eventually (Q.start (P.e u))] with q hq hq'
  exact hq.trans hq'.symm

lemma seam_back (hx : f x = b) : P.back =ᶠ[𝓝 x] P.upperBack Q := by
  have hb : f x ∈ Icc a b := by rw [hx]; exact right_mem_Icc.mpr P.ab.le
  obtain ⟨u,hu,_⟩ := P.coordinates hb
  have hc : ContinuousAt (fun y => (P.read u y,f y)) x :=
    (P.read_smooth u hb).continuousAt.prodMk A.smooth.continuous.continuousAt
  have ht : Tendsto (fun y => (P.read u y,f y)) (𝓝 x) (𝓝 (u,b)) := by
    have hh := hc.tendsto
    rw [P.read_eq _ hu,hx] at hh
    exact hh
  filter_upwards [P.read_near u hb,ht.eventually (P.seam_go Q u),
    ht.eventually (P.upper_forward Q u (left_mem_Icc.mpr Q.ab.le))] with y hy he hh
  have h : P.upperBack Q (P.upperGo Q (P.read u y,f y)) = A.incl (P.read u y) := hh.2.2
  rw [← he,hy.2,hy.1] at h
  exact h.symm

end Passage
end TwoLink.External.Morse
