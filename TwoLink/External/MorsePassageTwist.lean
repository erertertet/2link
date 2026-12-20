module

public import TwoLink.External.MorsePassageProject
public import TwoLink.External.MorseOrderGlue

/-!
# Inserting an ambient isotopy between two horizontal levels

Use a time change constant near the ends, so neither collar changes.
The diffeomorphism on the top level records the full isotopy.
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

abbrev Motion (A : Level n f a) :=
  ℝ → (A.Space ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ A.Space)

variable (I : Motion A)

def run (q : A.Space × ℝ) := I q.2 q.1
def undo (q : A.Space × ℝ) := (I q.2).symm q.1

def reindex (hs : ContMDiff (timeModel n) (𝓡 n) ∞ (run I))
    (hi : ContMDiff (timeModel n) (𝓡 n) ∞ (undo I))
    (h₀ : ∀ᶠ t in 𝓝 a, ∀ u, I t u = u)
    (h₁ : ∀ᶠ t in 𝓝 b, I t = I b) : Passage A B L R where
  ab := P.ab
  e := (I b).trans P.e
  go q := P.go (run I q,q.2)
  back := P.retarget A (undo I)
  forward u t ht := by
    have hj := hs.prodMk contMDiff_snd
    filter_upwards [(hj.continuous.continuousAt (x := (u,t))).eventually
      (P.forward (I t u) t ht)] with q hq
    have he : f (P.go (run I q,q.2)) = q.2 := hq.2.1
    have hb : P.back (P.go (run I q,q.2)) = A.incl (run I q) := hq.2.2
    refine ⟨hq.1.comp q (hj q),he,?_⟩
    rw [P.retarget_eq A _ hb,he]
    exact congrArg A.incl ((I q.2).symm_apply_apply _)
  reverse y hy := by
    obtain ⟨u,_,_⟩ := P.coordinates hy
    filter_upwards [(P.reverse _ hy).eventually_nhds] with z hz
    obtain ⟨v,hv,hv'⟩ := hz.self_of_nhds.2
    refine ⟨?_,(I (f z)).symm v,P.retarget_eq _ _ hv,?_⟩
    · have hr : ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ (P.read u) z := by
        apply A.lift_smooth
        apply hz.self_of_nhds.1.congr_of_eventuallyEq
        filter_upwards [hz] with w hw
        obtain ⟨p,hp,_⟩ := hw.2
        rw [comp_apply,P.read_eq _ hp,hp]
      have hu := (hi _).comp z (hr.prodMk (A.smooth z))
      apply ((A.incl_smooth _).comp z hu).congr_of_eventuallyEq
      filter_upwards [hz] with w hw
      obtain ⟨p,hp,_⟩ := hw.2
      simp only [P.retarget_eq _ _ hp,comp_apply,P.read_eq _ hp]
    change P.go (I (f z) ((I (f z)).symm v),f z) = z
    rwa [(I (f z)).apply_symm_apply]
  start u := by
    filter_upwards [P.start u,continuousAt_snd.eventually h₀] with q hq ht
    change P.go (I q.2 q.1,q.2) = _
    rw [ht,Prod.mk.eta]
    exact hq
  finish u := by
    have hj := hs.prodMk contMDiff_snd
    filter_upwards [(hj.continuous.continuousAt (x := (u,b))).eventually
      (P.finish (I b u)),continuousAt_snd.eventually h₁] with q hq ht
    change P.go (I q.2 q.1,q.2) = _
    have hh : P.go (I q.2 q.1,q.2) =
        R.lift.go (B.incl (P.e (I q.2 q.1)),q.2-b) := hq
    rw [hh,ht]
    rfl

def SmoothMotion (I : Motion A) : Prop :=
  ∀ q : A.Space × ℝ, q.2 ∈ Icc 0 1 → ContMDiffAt (timeModel n) (𝓡 n) ∞ (run I) q

def SmoothReverse (I : Motion A) : Prop :=
  ∀ q : A.Space × ℝ, q.2 ∈ Icc 0 1 → ContMDiffAt (timeModel n) (𝓡 n) ∞ (undo I) q

theorem twisted (h₀ : ∀ u, I 0 u = u) (hs : SmoothMotion I) (hi : SmoothReverse I) :
    ∃ Q : Passage A B L R, Q.e = (I 1).trans P.e := by
  obtain ⟨w,hw,_,hb,hz,ho⟩ := ramp P.ab
  let J : Motion A := fun t => I (w t)
  let q : A.Space × ℝ → A.Space × ℝ := fun z => (z.1,w z.2)
  have hq : ContMDiff (timeModel n) (timeModel n) ∞ q :=
    contMDiff_fst.prodMk (hw.contMDiff.comp contMDiff_snd)
  have hs' : ContMDiff (timeModel n) (𝓡 n) ∞ (run J) :=
    fun z => (hs (q z) (hb _)).comp z (hq z)
  have hi' : ContMDiff (timeModel n) (𝓡 n) ∞ (undo J) :=
    fun z => (hi (q z) (hb _)).comp z (hq z)
  have h₀' : ∀ᶠ t in 𝓝 a, ∀ u, J t u = u := by
    filter_upwards [hz a le_rfl] with t ht v
    simp only [J,ht,h₀]
  have h₁' : ∀ᶠ t in 𝓝 b, J t = J b := by
    filter_upwards [ho b le_rfl] with t ht
    simp only [J,ht,(ho _ le_rfl).self_of_nhds]
  refine ⟨P.reindex J hs' hi' h₀' h₁',?_⟩
  change (I (w b)).trans P.e = _
  rw [(ho _ le_rfl).self_of_nhds]

def twist (h₀ : ∀ u, I 0 u = u) (hs : SmoothMotion I) (hi : SmoothReverse I) :
    Passage A B L R := (P.twisted I h₀ hs hi).choose

lemma twist_e (h₀ : ∀ u, I 0 u = u) (hs : SmoothMotion I) (hi : SmoothReverse I) :
    (P.twist I h₀ hs hi).e = (I 1).trans P.e := (P.twisted I h₀ hs hi).choose_spec

end Passage
end TwoLink.External.Morse
