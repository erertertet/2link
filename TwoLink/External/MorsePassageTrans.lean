module

public import TwoLink.External.MorsePassageSeam

/-!
# Concatenation of passages with a common end shift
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

def joinGo (q : A.Space × ℝ) := if q.2 ≤ b then P.go q else P.upperGo Q q

def joinBack (y : X) := if f y ≤ b then P.back y else P.upperBack Q y

lemma left_go (u : A.Space) {t : ℝ} (ht : t ≤ b) :
    P.joinGo Q =ᶠ[𝓝 (u,t)] P.go := by
  rcases ht.eq_or_lt with rfl|h
  · filter_upwards [P.seam_go Q u] with q hq
    simp [joinGo,hq]
  filter_upwards [continuousAt_snd.eventually (gt_mem_nhds h)] with q hq
  exact ite_eq_left (le_of_lt hq)

lemma right_go (u : A.Space) {t : ℝ} (ht : b ≤ t) :
    P.joinGo Q =ᶠ[𝓝 (u,t)] P.upperGo Q := by
  rcases ht.eq_or_lt with rfl|h
  · filter_upwards [P.seam_go Q u] with q hq
    simp [joinGo,hq]
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds h)] with q hq
  exact ite_eq_right (not_le.mpr hq)

lemma left_back (hx : f x ≤ b) : P.joinBack Q =ᶠ[𝓝 x] P.back := by
  rcases hx.eq_or_lt with he|h
  · filter_upwards [P.seam_back Q he] with y hy
    simp [joinBack,hy]
  filter_upwards [A.smooth.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact ite_eq_left (le_of_lt hy)

lemma right_back (hx : b ≤ f x) : P.joinBack Q =ᶠ[𝓝 x] P.upperBack Q := by
  rcases hx.eq_or_lt with he|h
  · filter_upwards [P.seam_back Q he.symm] with y hy
    simp [joinBack,hy]
  filter_upwards [A.smooth.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact ite_eq_right (not_le.mpr hy)

private lemma transfer_go {u : A.Space} {t : ℝ}
    {G F : A.Space × ℝ → X} {H J : X → X}
    (hh : ∀ᶠ q in 𝓝 (u,t), ContMDiffAt (timeModel n) (𝓡 (n+1)) ∞ G q ∧
      f (G q) = q.2 ∧ H (G q) = A.incl q.1)
    (he : F =ᶠ[𝓝 (u,t)] G) (hk : J =ᶠ[𝓝 (G (u,t))] H) :
    ∀ᶠ q in 𝓝 (u,t), ContMDiffAt (timeModel n) (𝓡 (n+1)) ∞ F q ∧
      f (F q) = q.2 ∧ J (F q) = A.incl q.1 := by
  filter_upwards [hh,he.eventually_nhds,hh.self_of_nhds.1.continuousAt.eventually hk]
    with q hq he' hk'
  exact ⟨hq.1.congr_of_eventuallyEq he',by rw [he'.self_of_nhds,hq.2.1],
    by rw [he'.self_of_nhds,hk',hq.2.2]⟩

omit [IsManifold (𝓡 (n+1)) ∞ X] in
private lemma transfer_back {G F : A.Space × ℝ → X} {H J : X → X}
    (hh : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ H z ∧
      ∃ u : A.Space, H z = A.incl u ∧ G (u,f z) = z)
    (he : ∀ u, F =ᶠ[𝓝 (u,f x)] G) (hk : J =ᶠ[𝓝 x] H) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ J z ∧
      ∃ u : A.Space, J z = A.incl u ∧ F (u,f z) = z := by
  obtain ⟨u,hu,_⟩ := hh.self_of_nhds.2
  let read (z : X) := if h : f (H z) = a then A.point _ h else u
  have hr {z : X} {v : A.Space} (hz : H z = A.incl v) : read z = v := by
    have h : f (H z) = a := by rw [hz,A.height]
    dsimp only [read]
    rw [dite_eq_left h]
    exact A.injective hz
  have hc : ContinuousAt read x := by
    apply A.incl_embedding.isInducing.continuousAt_iff.mpr
    apply hh.self_of_nhds.1.continuousAt.congr_of_eventuallyEq
    filter_upwards [hh] with z hz
    obtain ⟨v,hv,_⟩ := hz.2
    rw [comp_apply,hr hv,hv]
  filter_upwards [hh,hk.eventually_nhds,
    (hc.prodMk A.smooth.continuous.continuousAt).eventually (he (read x))] with z hz hq ht
  obtain ⟨v,hv,hv'⟩ := hz.2
  refine ⟨hz.1.congr_of_eventuallyEq hq,v,hq.self_of_nhds.trans hv,?_⟩
  change F (read z,f z) = G (read z,f z) at ht
  rwa [hr hv,hv'] at ht

def trans : Passage A C L S where
  ab := P.ab.trans Q.ab
  e := P.e.trans Q.e
  go := P.joinGo Q
  back := P.joinBack Q
  forward u t ht := by
    rcases le_total t b with h|h
    · exact transfer_go (P.forward u t ⟨ht.1,h⟩) (P.left_go Q u h)
        (P.left_back Q ((P.go_height u ⟨ht.1,h⟩).trans_le h))
    have hv := P.upper_forward Q u ⟨h,ht.2⟩
    exact transfer_go hv (P.right_go Q u h)
      (P.right_back Q (h.trans_eq hv.self_of_nhds.2.1.symm))
  reverse y hy := by
    rcases le_total (f y) b with h|h
    · exact transfer_back (P.reverse _ ⟨hy.1,h⟩) (fun u => P.left_go Q u h) (P.left_back Q h)
    exact transfer_back (P.upper_reverse Q ⟨h,hy.2⟩) (fun u => P.right_go Q u h)
      (P.right_back Q h)
  start u := (P.left_go Q u P.ab.le).trans (P.start _)
  finish u := by
    filter_upwards [P.right_go Q u Q.ab.le,
      (P.via_smooth.continuous.continuousAt (x := (u,c))).eventually (Q.finish (P.e u))]
      with q hq ht
    exact hq.trans ht

lemma trans_e (u : A.Space) : (P.trans Q).e u = Q.e (P.e u) := rfl

end Passage
end TwoLink.External.Morse
