module

public import TwoLink.External.MorsePatch

/-!
# Translating a normal coordinate on a compact set

An ambient map to a plane may be smooth only near a compact set.
To add a prescribed vector, translate by a cutoff times the vector,
then apply the previous translation to the remaining fraction. No
values of the defining map enter the formula for this motion.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.NormalShift

open Set Filter Function Manifold Topology
open scoped Topology Manifold ContDiff Classical

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {g : X → E 2} {x : X}

abbrev model := (𝓡 5).prod (𝓡 2)

structure Motion (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] where
  go : X × E 2 → X
  center : ∀ x, go (x,0) = x
  smooth : ∀ x, ∀ᶠ q in 𝓝 (x,(0:E 2)), ContMDiffAt model (𝓡 5) ∞ go q

def Translates (g : X → E 2) (h : X × E 2 → X) (x : X) : Prop :=
  ∀ᶠ q in 𝓝 (x,(0:E 2)), g (h q) = g q.1 + q.2

def Local (g : X → E 2) (x : X) : Prop :=
  ∃ h : X × E 2 → X, (∀ᶠ y in 𝓝 x, h (y,0) = y) ∧
    (∀ᶠ q in 𝓝 (x,(0:E 2)), ContMDiffAt model (𝓡 5) ∞ h q) ∧ Translates g h x

structure Step (g : X → E 2) extends Motion X where
  b : X → ℝ
  regular : ContMDiff (𝓡 5) 𝓘(ℝ,ℝ) ∞ b
  shift : ∀ x, ∀ᶠ q in 𝓝 (x,(0:E 2)), g (go q) = g q.1 + b q.1 • q.2

namespace Step

variable (F : Step g) (G : Motion X)

def core : Set X := interior {y | F.b y = 1}

def pass (q : X × E 2) := (F.go q,(1-F.b q.1) • q.2)

lemma pass_zero (x : X) : F.pass (x,0) = (x,0) := by simp [pass,F.center]

lemma pass_smooth (x : X) :
    ∀ᶠ q in 𝓝 (x,(0:E 2)), ContMDiffAt model model ∞ F.pass q := by
  filter_upwards [F.smooth x] with q hq
  exact hq.prodMk ((contMDiffAt_const.sub ((F.regular _).comp q contMDiffAt_fst)).smul
    contMDiffAt_snd)

lemma pass_tendsto (x : X) : Tendsto F.pass (𝓝 (x,0)) (𝓝 (x,0)) := by
  simpa only [F.pass_zero] using (F.pass_smooth x).self_of_nhds.continuousAt.tendsto

def before : Motion X where
  go := G.go ∘ F.pass
  center x := by rw [comp_apply,F.pass_zero,G.center]
  smooth x := by
    filter_upwards [F.pass_smooth x,(F.pass_tendsto x).eventually (G.smooth x)] with q hq hq'
    exact hq'.comp q hq

lemma combine (h : x ∈ F.core ∨ Translates g G.go x) : Translates g (F.before G).go x := by
  rcases h with hx|hx
  · have hb : ∀ᶠ y in 𝓝 x, F.b y = 1 := mem_interior_iff_mem_nhds.mp hx
    filter_upwards [F.shift x,continuousAt_fst.eventually hb] with q hq hb'
    simp only [before,comp_apply,pass,hb',sub_self,zero_smul,G.center,hq,one_smul]
  filter_upwards [F.shift x,(F.pass_tendsto x).eventually hx] with q hq hq'
  change g (G.go (F.pass q)) = _
  rw [hq']
  change g (F.go q) + (1-F.b q.1) • q.2 = _
  rw [hq,add_assoc,← add_smul,add_sub_cancel,one_smul]

lemma finite (g : X → E 2) (J : Finset (Step g)) :
    ∃ G : Motion X, ∀ x ∈ ⋃ F ∈ J, F.core, Translates g G.go x := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨⟨Prod.fst,fun _ => rfl,fun _ => Eventually.of_forall fun _ => contMDiffAt_fst⟩,by simp⟩
  | @insert F J _ ih =>
    obtain ⟨G,hG⟩ := ih
    refine ⟨F.before G,fun x hx => F.combine G ?_⟩
    rw [Finset.set_biUnion_insert] at hx
    exact hx.imp_right (hG x)

variable [IsManifold (𝓡 5) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem at_point (h : Local g x) : ∃ F : Step g, x ∈ F.core := by
  obtain ⟨u,hc,hs,ht⟩ := h
  have hh : ∀ᶠ y in 𝓝 x, u (y,0) = y ∧
      (∀ᶠ q in 𝓝 (y,(0:E 2)), ContMDiffAt model (𝓡 5) ∞ u q) ∧ Translates g u y := by
    have hv : Tendsto (fun y : X => (y,(0:E 2))) (𝓝 x) (𝓝 (x,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact hc.and ((hv.eventually (eventually_eventually_nhds.mpr hs)).and
      (hv.eventually (eventually_eventually_nhds.mpr ht)))
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hh
  obtain ⟨b,hb,h₁,h₀⟩ := Morse.cutoff 5 ho hx
  let w (q : X × E 2) := (q.1,b q.1 • q.2)
  let H (q : X × E 2) := if q.1 ∈ U then u (w q) else q.1
  have hw : ContMDiff model model ∞ w := fun q =>
    contMDiffAt_fst.prodMk (((hb _).comp q contMDiffAt_fst).smul contMDiffAt_snd)
  have hw' (y : X) : Tendsto w (𝓝 (y,0)) (𝓝 (y,0)) := by
    simpa [w] using (hw (y,0)).continuousAt.tendsto
  have he (y : X) (hy : y ∉ U) : H =ᶠ[𝓝 (y,(0:E 2))] Prod.fst := by
    filter_upwards [continuousAt_fst.eventually (h₀ y hy)] with q hq
    by_cases ha : q.1 ∈ U
    · simp only [H,ha,ite_true,w,hq,zero_smul,(hU ha).1]
    exact ite_eq_right ha
  have center (y : X) : H (y,0) = y := by
    by_cases hy : y ∈ U
    · simp [H,w,hy,(hU hy).1]
    simp [H,hy]
  have smooth (y : X) :
      ∀ᶠ q in 𝓝 (y,(0:E 2)), ContMDiffAt model (𝓡 5) ∞ H q := by
    by_cases hy : y ∈ U
    · filter_upwards [(hw' y).eventually (hU hy).2.1,
        (ho.preimage continuous_fst).eventually_mem hy] with q hd hq
      apply (hd.comp q (hw q)).congr_of_eventuallyEq
      filter_upwards [(ho.preimage continuous_fst).eventually_mem hq] with r hr
      exact ite_eq_left hr
    exact (eventually_eventually_nhds.mpr (he y hy)).mono fun _ h =>
      contMDiffAt_fst.congr_of_eventuallyEq h
  refine ⟨⟨⟨H,center,smooth⟩,b,hb,?_⟩,mem_interior_iff_mem_nhds.mpr h₁⟩
  intro y
  by_cases hy : y ∈ U
  · filter_upwards [(hw' y).eventually (hU hy).2.2,
      (ho.preimage continuous_fst).eventually_mem hy] with q hq hq'
    rw [show H q = u (w q) from ite_eq_left hq']
    exact hq
  filter_upwards [he y hy,continuousAt_fst.eventually (h₀ y hy)] with q hq hb'
  simp only [hq,hb',zero_smul,add_zero]

end Step

theorem uniform [IsManifold (𝓡 5) ∞ X] [T2Space X] [SecondCountableTopology X]
    {K : Set X} (hk : IsCompact K) (h : ∀ x ∈ K, Local g x) :
    ∃ G : Motion X, ∀ x ∈ K, Translates g G.go x := by
  obtain ⟨J,hj⟩ := hk.elim_finite_subcover (fun F : Step g => F.core)
    (fun _ => isOpen_interior) (fun _ hx => mem_iUnion.mpr (Step.at_point (h _ hx)))
  obtain ⟨G,hG⟩ := Step.finite g J
  exact ⟨G,fun x hx => hG _ (hj hx)⟩

end TwoLink.External.NormalShift
