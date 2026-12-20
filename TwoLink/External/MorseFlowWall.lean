module

public import TwoLink.External.MorseFlow

/-!
# A prescribed collar along the wall of a Morse band

The wall is the part of the frontier inside the closed range of heights.
A local model near it must preserve the side of the wall for small time.
For larger times its analytic formulas need only hold near paths on the
wall itself. The model need not define a global flow on the manifold.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold Metric

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {S : Set X} {f : X → ℝ} {a b : ℝ}

def band (f : X → ℝ) (S : Set X) (a b : ℝ) := S ∩ f ⁻¹' Icc a b

def Preserves (S : Set X) (G : X × ℝ → X) (q : X × ℝ) : Prop :=
  ∀ᶠ z in 𝓝 q, G z ∈ S ↔ z.1 ∈ S

structure WallModel (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (S : Set X) (a b : ℝ) where
  U : Set X
  open_set : IsOpen U
  covers : band f (frontier S) a b ⊆ U
  lift : LocalShift n f U
  preserves : ∀ x ∈ band f (frontier S) a b, Preserves S lift.go (x,0)
  stays : ∀ x ∈ band f (frontier S) a b, ∀ t, f x + t ∈ Icc a b →
    lift.go (x,t) ∈ band f (frontier S) a b
  add : ∀ x ∈ band f (frontier S) a b, ∀ t, f x + t ∈ Icc a b →
    ∀ s, f x + t + s ∈ Icc a b → ∀ᶠ q in 𝓝 ((x,t),s),
      lift.go (lift.go q.1,q.2) = lift.go (q.1.1,q.1.2 + q.2)

namespace WallModel

variable (W : WallModel n f S a b)

abbrev wall (f : X → ℝ) (S : Set X) (a b : ℝ) := band f (frontier S) a b

structure Compatible (T : Step n f (band f S a b)) : Prop where
  go_side : ∀ x ∈ band f S a b, ∀ t, |t| < T.radius → Preserves S T.go (x,t)
  back_side : ∀ x ∈ band f S a b, ∀ t, |t| < T.radius → Preserves S T.back (x,t)
  agrees : ∀ x ∈ wall f S a b, ∀ t, |t| < T.radius →
    T.go =ᶠ[𝓝 (x,t)] W.lift.go

lemma uniform_time {K : Set X} (hk : IsCompact K) {P : X × ℝ → Prop}
    (h : ∀ x ∈ K, ∀ᶠ q in 𝓝 (x,(0:ℝ)), P q) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ t, |t| < r → ∀ᶠ q in 𝓝 (x,t), P q := by
  have hs : K ×ˢ ({0} : Set ℝ) ⊆ {z | ∀ᶠ q in 𝓝 z, P q} := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = 0 := ht
    exact h x hx
  obtain ⟨_,V,_,hv,hK,hV,h'⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_setOfPred_eventually_nhds hs
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hv _ (hV (mem_singleton _))
  exact ⟨r,hr,fun _ hx _ ht => h' ⟨hK hx,
    hr' (by rwa [mem_ball,dist_zero_right,Real.norm_eq_abs])⟩⟩

lemma wall_compact (hs : IsClosed S) (hk : IsCompact (band f S a b)) :
    IsCompact (wall f S a b) := by
  have he : wall f S a b = frontier S ∩ band f S a b :=
    Subset.antisymm (fun _ hx => ⟨hx.1,hs.frontier_subset hx.1,hx.2⟩) fun _ hx => ⟨hx.1,hx.2.2⟩
  rw [he]
  exact hk.inter_left isClosed_frontier

lemma compatible {T : Step n f (band f S a b)} (hs : IsClosed S)
    (hk : IsCompact (band f S a b))
    (he : ∀ x ∈ wall f S a b, T.go =ᶠ[𝓝 (x,(0:ℝ))] W.lift.go) :
    ∃ T' : Step n f (band f S a b), W.Compatible T' := by
  have he₀ (x : X) (hx : x ∈ band f S a b) : Preserves S T.go (x,0) := by
    by_cases h : x ∈ frontier S
    · have hw : x ∈ wall f S a b := ⟨h,hx.2⟩
      filter_upwards [W.preserves x hw,he x hw] with q hq hq'
      rwa [hq']
    have hx' : x ∈ interior S := by
      by_contra hn
      exact h ⟨subset_closure hx.1,hn⟩
    have ht : Tendsto T.go (𝓝 (x,0)) (𝓝 x) := by
      have hv := T.forward x hx 0 (by rw [abs_zero]; exact T.pos)
      simpa only [T.center x hx] using hv.smooth.continuousAt.tendsto
    have hu := mem_interior_iff_mem_nhds.mp hx'
    filter_upwards [ht hu,continuousAt_fst.preimage_mem_nhds hu] with q hq hq'
    exact iff_of_true hq hq'
  have he₁ (x : X) (hx : x ∈ band f S a b) : Preserves S T.back (x,0) := by
    have hv := T.reverse x hx 0 (by rw [abs_zero]; exact T.pos)
    have hc : T.back (x,0) = x := by
      have hh : T.back (T.go (x,0),0) = x :=
        (T.forward x hx 0 (by rw [abs_zero]; exact T.pos)).cancel
      rwa [T.center x hx] at hh
    have ht : Tendsto (fun z => (T.back z,z.2)) (𝓝 (x,(0:ℝ))) (𝓝 (x,0)) := by
      simpa only [hc] using (hv.smooth.continuousAt.prodMk continuousAt_snd).tendsto
    filter_upwards [ht.eventually (he₀ x hx),hv] with q hq hq'
    have h : T.go (T.back q,q.2) ∈ S ↔ T.back q ∈ S := hq
    rw [hq'.2.2] at h
    exact h.symm
  obtain ⟨r,hr,h₁⟩ := uniform_time hk he₀
  obtain ⟨s,hs',h₂⟩ := uniform_time hk he₁
  obtain ⟨t,ht,h₃⟩ := uniform_time (wall_compact hs hk) he
  let r' := min T.radius (min r (min s t))
  have h0 : 0 < r' := lt_min T.pos (lt_min hr (lt_min hs' ht))
  let T' : Step n f (band f S a b) :=
    ⟨T.go,T.back,r',h0,T.center,fun x hx u hu => T.forward x hx u (lt_min_iff.mp hu).1,
      fun x hx u hu => T.reverse x hx u (lt_min_iff.mp hu).1⟩
  refine ⟨T',fun _ hx _ hu => h₁ _ hx _ ?_,fun _ hx _ hu => h₂ _ hx _ ?_,
    fun _ hx _ hu => h₃ _ hx _ ?_⟩
  all_goals simp only [T',r',lt_min_iff] at hu; tauto

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem step (hf : Smooth n f) (hs : IsClosed S) (hk : IsCompact (band f S a b))
    (hr : ∀ x ∈ band f S a b, ¬ Critical n f x) :
    ∃ T : Step n f (band f S a b), W.Compatible T := by
  obtain ⟨F,hF,he⟩ := W.lift.extend W.open_set (wall_compact hs hk).isClosed W.covers
  obtain ⟨G,hG,he'⟩ := F.complete hf hk hr
  obtain ⟨T,hT⟩ := G.step hk hG
  apply W.compatible (T := T) hs hk
  intro x hx
  rw [hT]
  exact (he' x (hF hx)).trans (he x hx)

end WallModel

end TwoLink.External.Morse
