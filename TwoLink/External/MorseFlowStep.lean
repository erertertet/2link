module

public import TwoLink.External.MorseFlowGraph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A common invertible step around a compact set

Uniform injectivity near the zero section makes the pointwise local
inverses agree. Compactness then gives a uniform time for the step and
its inverse. Both formulas hold in ambient neighborhoods, including
at the extreme levels of a compact band.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold Metric

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {K : Set X} {f : X → ℝ}

/-- The time parameter is held fixed when applying the inverse. -/
def Valid (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (d : ℝ) (G B : X × ℝ → X) (q : X × ℝ) : Prop :=
  ∀ᶠ z in 𝓝 q, ContMDiffAt (timeModel n) (𝓡 n) ∞ G z ∧
    f (G z) = f z.1 + d * z.2 ∧ B (G z,z.2) = z.1

structure Step (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (K : Set X) where
  go : X × ℝ → X
  back : X × ℝ → X
  radius : ℝ
  pos : 0 < radius
  center : ∀ x ∈ K, go (x,0) = x
  forward : ∀ x ∈ K, ∀ t, |t| < radius → Valid n f 1 go back (x,t)
  reverse : ∀ x ∈ K, ∀ t, |t| < radius → Valid n f (-1) back go (x,t)

namespace Shift

variable [IsManifold (𝓡 n) ∞ X] (F : Shift n X)

theorem uniform [T2Space X] (hk : IsCompact K) :
    ∃ U, K ×ˢ ({0} : Set ℝ) ⊆ U ∧ IsOpen U ∧ InjOn F.graph U := by
  apply RegularLevel.uniform_inj (hk.prod isCompact_singleton)
  · rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
    obtain rfl : t = 0 := ht
    obtain rfl : s = 0 := hs
    rwa [F.graph_zero,F.graph_zero] at he
  · rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    exact (F.graph_local x).contMDiffAt.continuousAt
  rintro ⟨x,t⟩ ⟨_,ht⟩
  obtain rfl : t = 0 := ht
  obtain ⟨φ,hp,he⟩ := F.graph_local x
  refine ⟨φ.source,φ.open_source.mem_nhds hp,fun _ hz _ hw h => ?_⟩
  exact φ.toPartialEquiv.injOn hz hw ((he hz).symm.trans (h.trans (he hw)))

def inverse (U : Set (X × ℝ)) (q : X × ℝ) : X :=
  letI : Nonempty (X × ℝ) := ⟨q⟩
  (invFunOn F.graph U q).1

variable {U : Set (X × ℝ)} {x : X}

omit [IsManifold (𝓡 n) ∞ X] in
lemma inverse_left (hi : InjOn F.graph U) {q : X × ℝ} (hq : q ∈ U) :
    F.inverse U (F.go q,q.2) = q.1 := by
  let : Nonempty (X × ℝ) := ⟨q⟩
  exact congrArg Prod.fst (hi.leftInvOn_invFunOn hq)

omit [IsManifold (𝓡 n) ∞ X] in
lemma valid_forward (hu : U ∈ 𝓝 (x,(0:ℝ))) (hi : InjOn F.graph U) (he : x ∈ F.exactSet f) :
    Valid n f 1 F.go (F.inverse U) (x,0) := by
  filter_upwards [F.smooth x,he,hu] with q hs hq hq'
  exact ⟨hs,by rwa [one_mul],F.inverse_left hi hq'⟩

lemma valid_reverse (hu : U ∈ 𝓝 (x,(0:ℝ))) (hi : InjOn F.graph U) (he : x ∈ F.exactSet f) :
    Valid n f (-1) (F.inverse U) F.go (x,0) := by
  let h := F.graph_local x
  let L := h.localInverse
  have hl : L (x,0) = (x,0) := by
    simpa only [F.graph_zero] using h.localInverse_left_inv h.localInverse_mem_target
  have hm : (x,(0:ℝ)) ∈ L.source := by
    simpa only [F.graph_zero] using h.localInverse_mem_source
  have ht : Tendsto L (𝓝 (x,0)) (𝓝 (x,0)) := by
    have hc : ContinuousAt L (x,0) := by
      simpa only [F.graph_zero] using h.continuousAt_localInverse
    simpa only [hl] using hc.tendsto
  have hr : ∀ᶠ q in 𝓝 (x,(0:ℝ)), F.graph (L q) = q :=
    (L.open_source.eventually_mem hm).mono fun _ hq => h.localInverse_right_inv hq
  have hB : F.inverse U =ᶠ[𝓝 (x,(0:ℝ))] fun q => (L q).1 := by
    filter_upwards [hr,ht hu] with q hq hq'
    have h₁ : F.inverse U (F.graph (L q)) = (L q).1 := F.inverse_left hi hq'
    rwa [hq] at h₁
  filter_upwards [eventually_eventually_nhds.mpr hB,hr,ht.eventually he,
    L.open_source.eventually_mem hm] with q hq hr' he' hm'
  refine ⟨(h.contMDiffOn_localInverse.contMDiffAt
    (L.open_source.mem_nhds hm')).fst.congr_of_eventuallyEq hq,?_⟩
  have h₁ : F.go (L q) = q.1 := congrArg Prod.fst hr'
  have h₂ := congrArg Prod.snd hr'
  change (L q).2 = q.2 at h₂
  have hb : (F.inverse U q,q.2) = L q := Prod.ext hq.self_of_nhds h₂.symm
  rw [hb,hq.self_of_nhds,← h₁,he',h₂,neg_one_mul,add_neg_cancel_right]
  exact ⟨rfl,rfl⟩

theorem step [T2Space X] (hk : IsCompact K) (he : K ⊆ F.exactSet f) :
    ∃ T : Step n f K, T.go = F.go := by
  obtain ⟨U,hs,ho,hi⟩ := F.uniform hk
  let W := {q | Valid n f 1 F.go (F.inverse U) q ∧ Valid n f (-1) (F.inverse U) F.go q}
  have hw : IsOpen W := isOpen_setOfPred_eventually_nhds.inter isOpen_setOfPred_eventually_nhds
  have hW : K ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = 0 := ht
    have hu := ho.mem_nhds (hs (show (x,0) ∈ K ×ˢ ({0} : Set ℝ) from ⟨hx,rfl⟩))
    exact ⟨F.valid_forward hu hi (he hx),F.valid_reverse hu hi (he hx)⟩
  obtain ⟨V,S,_,hS,hv,hs',hsub⟩ := generalized_tube_lemma hk isCompact_singleton hw hW
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hS _ (hs' (mem_singleton _))
  have ha (x : X) (hx : x ∈ K) (t : ℝ) (ht : |t| < r) : (x,t) ∈ W :=
    hsub ⟨hv hx,hr' (by rwa [mem_ball,dist_zero_right,Real.norm_eq_abs])⟩
  exact ⟨⟨F.go,F.inverse U,r,hr,fun x _ => F.center x,
    fun x hx t ht => (ha x hx t ht).1,fun x hx t ht => (ha x hx t ht).2⟩,rfl⟩

end Shift

end TwoLink.External.Morse
