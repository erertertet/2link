module

public import TwoLink.External.EngulfSweepMove

/-!
# Accumulation of counterexamples in smooth families

During the homotopy the reference plate can have self-intersections or
meet the protected set. We retain the weaker property that arbitrarily
nearby members of a finite-dimensional smooth family are embedded,
disjoint in their interiors and cannot be engulfed. This property passes
across a patch by adjoining a five-dimensional translation parameter.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Filter Topology Function Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {p : ℕ} {K : Set X} {f : E p → X}
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {G : T × E p → X}

def SmoothNear (G : T × E p → X) : Prop :=
  ∀ x ∈ box p, ∀ᶠ z in 𝓝 ((0:T),x), ContMDiffAt 𝓘(ℝ,T × E p) (𝓡 5) ∞ G z

def Acc (K : Set X) (f : E p → X) : Prop :=
  ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : NormedSpace ℝ T)
    (_ : FiniteDimensional ℝ T) (G : T × E p → X),
      (∀ x, G (0,x) = f x) ∧ SmoothNear G ∧
      ∃ᶠ t in 𝓝 (0 : T), Bad K (fun x => G (t,x))

theorem Bad.acc (h : Bad K f) (hf : ContMDiff (𝓡 p) (𝓡 5) ∞ f) : Acc K f :=
  ⟨ℝ,inferInstance,inferInstance,inferInstance,f ∘ Prod.snd,fun _ => rfl,
    fun _ _ => Eventually.of_forall (hf.comp contDiff_snd.contMDiff),
    (Eventually.of_forall fun _ => h).frequently⟩

theorem Acc.not_covered (h : Acc K f) (A : Cell X) (ha : K ⊆ range A.map) :
    ¬∀ x ∈ box p, f x ∈ range A.map := by
  intro hf
  obtain ⟨T,_,_,_,G,hg,hs,hb⟩ := h
  have hh : ∀ᶠ t in 𝓝 (0:T), ∀ x ∈ box p, G (t,x) ∈ range A.map := by
    apply tube (box_compact _)
    intro x hx
    exact (hs _ hx).self_of_nhds.continuousAt.eventually
      (A.open_range.eventually_mem (by rw [hg]; exact hf x hx))
  obtain ⟨t,ht,hm⟩ := (hb.and_eventually hh).exists
  exact ht.2.2 ⟨A,union_subset ha (image_subset_iff.mpr fun _ hx => hm _ hx)⟩

lemma smooth_coord {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : Cell X) {g : D → X} {a : D}
    (h : ∀ᶠ z in 𝓝 a, ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ g z)
    (he : g a ∈ range e.map) :
    ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ (e.inv ∘ g) z := by
  filter_upwards [h,h.self_of_nhds.continuousAt.eventually (e.open_range.eventually_mem he)]
    with z hz hm
  exact contMDiffAt_iff_contDiffAt.mp ((e.inv_diff hm).1.comp z hz)

namespace MovePatch

variable (P : MovePatch X p) {q : E p → E 5}

def family (q : E p → E 5) (G : T × E p → X) (z : (T × E 5) × E p) :=
  P.move (fun x => q x + z.1.2) (fun x => G (z.1.1,x)) z.2

lemma family_smooth (hg : SmoothNear G) (he : ∀ x ∈ P.B, G (0,x) ∈ range P.e.map)
    (hq : ∀ x ∈ P.B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z) :
    SmoothNear (P.family q G) := by
  intro x hx
  let D := (T × E 5) × E p
  let z₀ : D := (0,x)
  let π (z : D) := (z.1.1,z.2)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.fst.prodMk contDiff_snd
  have ht : Tendsto π (𝓝 z₀) (𝓝 (0,x)) := hπ.continuous.continuousAt
  have hs : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ,D) (𝓡 5) ∞ (G ∘ π) z :=
    (ht.eventually (hg x hx)).mono fun z h => h.comp z (hπ.contMDiff z)
  by_cases hb : x ∈ tsupport P.H.h
  · have hm := he x (interior_subset (P.supp hb))
    have hd := smooth_coord P.e hs (show (G ∘ π) z₀ ∈ range P.e.map from hm)
    let v (z : D) := P.e.inv (G (π z)) + P.H.h z.2 • (q z.2 + z.1.2)
    have hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ v z := by
      filter_upwards [hd,continuousAt_snd.eventually (hq x (interior_subset (P.supp hb)))]
        with z hz h
      exact hz.add ((P.H.smooth.comp contDiff_snd).contDiffAt.smul
        ((h.comp z contDiffAt_snd).add contDiffAt_fst.snd))
    have eq : P.family q G =ᶠ[𝓝 z₀] P.e.map ∘ v := by
      filter_upwards [hs.self_of_nhds.continuousAt.eventually
        (P.e.open_range.eventually_mem hm)] with z hz
      exact P.move_in hz
    filter_upwards [hv,eventually_eventually_nhds.mpr eq] with z hz he'
    exact ((P.e.regular _).contMDiffAt.comp z hz.contMDiffAt).congr_of_eventuallyEq he'
  · have eq : P.family q G =ᶠ[𝓝 z₀] G ∘ π := by
      filter_upwards [continuousAt_snd.eventually
        ((isClosed_tsupport P.H.h).isOpen_compl.eventually_mem hb)] with z hz
      exact P.move_out hz
    filter_upwards [hs,eventually_eventually_nhds.mpr eq] with z hz he'
    exact hz.congr_of_eventuallyEq he'

variable [FiniteDimensional ℝ T] [T2Space X]

theorem family_bad {y : E 5} (h₀ : AddPoint X) (h₁ : p = 2 → AddPlate 1 X)
    (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (hg : SmoothNear G) (he : ∀ x ∈ P.B, G (0,x) ∈ range P.e.map)
    (hq : ∀ x ∈ P.B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z)
    (hr : Bridge P.B P.H (P.e.inv ∘ fun x => G (0,x)) q y)
    (hb : ∃ᶠ t in 𝓝 (0 : T), Bad K (fun x => G (t,x))) :
    ∃ᶠ z in 𝓝 (0 : T × E 5), Bad K (fun x => P.family q G (z,x)) := by
  have he' : ∀ᶠ t in 𝓝 (0:T), ∀ x ∈ P.B, G (t,x) ∈ range P.e.map :=
    tube P.compact fun _ hx => (hg _ (P.sub hx)).self_of_nhds.continuousAt.eventually
      (P.e.open_range.eventually_mem (he _ hx))
  have hg' : ∀ᶠ t in 𝓝 (0:T), ∀ x ∈ box p, ∀ᶠ z in 𝓝 (t,x),
      ContMDiffAt 𝓘(ℝ,T × E p) (𝓡 5) ∞ G z :=
    tube (box_compact _) fun _ hx => eventually_eventually_nhds.mpr (hg _ hx)
  have hu (x) (hx : x ∈ P.B) := smooth_coord P.e (hg x (P.sub hx)) (he x hx)
  have hr' : ∀ᶠ t in 𝓝 (0:T), Bridge P.B P.H (P.e.inv ∘ fun x => G (t,x)) q y :=
    Bridge.stable (U := fun t => P.e.inv ∘ fun x => G (t,x)) (Q := fun _ => q)
      (Y := fun _ => y) P.compact hr hu (fun _ hx =>
        (continuousAt_snd.eventually (hq _ hx)).mono fun z h => h.comp z contDiffAt_snd) contDiff_const
  intro hn
  obtain ⟨t,hbad,het,hgt,hrt,hn'⟩ :=
    (hb.and_eventually (he'.and (hg'.and (hr'.and hn.curry_nhds)))).exists
  have ht : ContDiff ℝ ∞ (fun x : E p => (t,x)) := contDiff_const.prodMk contDiff_id
  have hf (x) (hx : x ∈ box p) :
      ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 p) (𝓡 5) ∞ (fun a => G (t,a)) z :=
    (ht.continuous.continuousAt.eventually (hgt x hx)).mono fun z h =>
      h.comp z (ht.contMDiff z)
  exact P.often_bad h₀ h₁ hp hk hbad het (fun _ hx => (hf _ hx).self_of_nhds)
    (fun _ hx => smooth_coord _ (hf _ (P.sub hx)) (het _ hx)) hq hrt hn'

theorem acc {y : E 5} (h₀ : AddPoint X) (h₁ : p = 2 → AddPlate 1 X)
    (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (he : ∀ x ∈ P.B, f x ∈ range P.e.map)
    (hq : ∀ x ∈ P.B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z)
    (hr : Bridge P.B P.H (P.e.inv ∘ f) q y) (hf : Acc K f) :
    Acc K (P.move q f) := by
  obtain ⟨T,_,_,_,G,hg,hs,hb⟩ := hf
  have hg' : (fun x => G (0,x)) = f := funext hg
  have he' : ∀ x ∈ P.B, G (0,x) ∈ range P.e.map := fun x hx => by rw [hg]; exact he _ hx
  refine ⟨T × E 5,inferInstance,inferInstance,inferInstance,P.family q G,?_,
    P.family_smooth hs he' hq,P.family_bad h₀ h₁ hp hk hs he' hq (by rw [hg']; exact hr) hb⟩
  intro x
  change P.move (fun z => q z + 0) (fun z => G (0,z)) x = P.move q f x
  rw [hg']
  simp

end MovePatch
end TwoLink.External.Engulf.Sweep
