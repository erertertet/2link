module

public import TwoLink.External.MorseCancelPanel

/-!
# Regularity in product coordinates between the two critical levels
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}
  {u v : ℝ} {A : Level 2 f a} {B : Level 2 f b}
  {L : EndShift 3 f a} {R : EndShift 3 f b}

namespace Cancellation

def MotionSlope (A : Level 2 f a) (g : A.Space × ℝ → ℝ) (q : A.Space × ℝ) : Prop :=
  ∃ p : ℝ → A.Space × ℝ, p 0 = q ∧ ContMDiffAt 𝓘(ℝ,ℝ) (timeModel 2) ∞ p 0 ∧
    ∃ t ≠ 0, HasDerivAt (g ∘ p) t 0

structure ProductPanel (A : Level 2 f a) (b u v : ℝ) where
  g : A.Space × ℝ → ℝ
  smooth : ∀ q : A.Space × ℝ, q.2 ∈ Icc a b → ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞ g q
  slope : ∀ q : A.Space × ℝ, q.2 ∈ Icc a b → MotionSlope A g q
  range : ∀ q : A.Space × ℝ, q.2 ∈ Icc a b → g q ∈ Icc u v

namespace ProductPanel

variable (M : ProductPanel A b u v) (P : Passage A B L R) {y : X}

def ambient (z : X) : ℝ := if h : f (P.back z) = a then M.g (A.point _ h,f z) else f z

lemma ambient_eq {w : A.Space} (he : P.back y = A.incl w) :
    M.ambient P y = M.g (w,f y) := by
  have hh : f (P.back y) = a := by rw [he,A.height]
  rw [ambient,dite_eq_left hh,show A.point _ hh = w from A.injective he]

lemma ambient_go (w : A.Space) {t : ℝ} (ht : t ∈ Icc a b) :
    M.ambient P ∘ P.go =ᶠ[𝓝 (w,t)] M.g := by
  filter_upwards [P.forward w _ ht] with q hq
  rw [comp_apply,M.ambient_eq P hq.2.2,hq.2.1]

lemma ambient_back (w : A.Space) (hy : f y ∈ Icc a b) :
    M.ambient P =ᶠ[𝓝 y] fun z => M.g (P.read w z,f z) :=
  (P.read_near w hy).mono fun _ h => M.ambient_eq _ h.1.symm

def panel : Panel f a b u v where
  g := M.ambient P
  smooth y hy := by
    obtain ⟨w,_,_⟩ := P.coordinates hy
    exact ((M.smooth (P.read w y,f y) hy).comp y
      ((P.read_smooth w hy).prodMk (A.smooth y))).congr_of_eventuallyEq (M.ambient_back P w hy)
  slope y hy := by
    obtain ⟨w,hw,hw'⟩ := P.coordinates hy
    obtain ⟨p,hp,hs,t,ht,hd⟩ := M.slope (w,f y) hy
    have hc := hs.continuousAt.tendsto
    rw [hp] at hc
    have hm : ContMDiffAt (timeModel 2) (𝓡 3) ∞ P.go (p 0) := by
      rw [hp]
      exact P.go_smooth w hy
    exact ⟨P.go ∘ p,by rw [comp_apply,hp,hw'],hm.comp 0 hs,t,ht,
      hd.congr_of_eventuallyEq (hc.eventually (M.ambient_go P w hy))⟩
  range y hy := by
    obtain ⟨w,hw,_⟩ := P.coordinates hy
    rw [M.ambient_eq P hw]
    exact M.range _ hy

lemma seam {t : ℝ} (ht : t ∈ Icc a b) {g : X → ℝ}
    (h : ∀ w, g ∘ P.go =ᶠ[𝓝 (w,t)] M.g) (hy : f y = t) :
    g =ᶠ[𝓝 y] M.ambient P := by
  have hy' : f y ∈ Icc a b := by rwa [hy]
  obtain ⟨w,hw,_⟩ := P.coordinates hy'
  have hc : ContinuousAt (fun z => (P.read w z,f z)) y :=
    (P.read_smooth w hy').continuousAt.prodMk A.smooth.continuous.continuousAt
  have hn : Tendsto (fun z => (P.read w z,f z)) (𝓝 y) (𝓝 (w,t)) := by
    have hh := hc.tendsto
    rw [P.read_eq _ hw,hy] at hh
    exact hh
  filter_upwards [P.read_near w hy',hn.eventually (h w),M.ambient_back P w hy']
    with z hz he hq
  rw [hq,← he,comp_apply,hz.2]

theorem replace (J : Panel f u a u v) (K : Panel f b v u v)
    (hu : u < a) (hv : b < v)
    (hJ : ∀ w, J.g ∘ P.go =ᶠ[𝓝 (w,a)] M.g)
    (hK : ∀ w, K.g ∘ P.go =ᶠ[𝓝 (w,b)] M.g)
    (h₀ : ∀ z, f z = u → J.g =ᶠ[𝓝 z] f) (h₁ : ∀ z, f z = v → K.g =ᶠ[𝓝 z] f) :
    Nonempty (Replacement f u v) := by
  let H := M.panel P
  have h (z : X) (hz : f z = a) : J.g =ᶠ[𝓝 z] H.g :=
    M.seam P (left_mem_Icc.mpr P.ab.le) hJ hz
  let G := J.append H A.smooth h
  have h' (z : X) (hz : f z = b) : G.g =ᶠ[𝓝 z] K.g :=
    (J.join_right H A.smooth h (P.ab.le.trans_eq hz.symm)).trans
      (M.seam P (right_mem_Icc.mpr P.ab.le) hK hz).symm
  apply (G.append K A.smooth h').replace A.smooth
  rintro z (hz|hz)
  · exact (G.join_left K A.smooth h' (hz.trans_le (hu.trans P.ab).le)).trans
      ((J.join_left H A.smooth h (hz.trans_le hu.le)).trans (h₀ _ hz))
  exact (G.join_right K A.smooth h' (hv.le.trans_eq hz.symm)).trans (h₁ _ hz)

end ProductPanel
end Cancellation
end TwoLink.External.Morse
