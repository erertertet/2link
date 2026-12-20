module

public import TwoLink.External.MorseMergeContact
public import TwoLink.External.MorseFlowLocal
public import TwoLink.External.MorseOrderExtreme

/-!
# Contact occurs only at a critical point

A downward shift moves a regular point into the strict sublevel.
Nearby points on either side follow a connected interval of shifts,
so both sides would have to contain the same shifted point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Metric Filter Manifold

variable {X : Type} [TopologicalSpace X] {V S : Set X} {f : X → ℝ} {x y : X}

namespace Sides

lemma constant (h : Sides f V y) (hs : IsPreconnected S)
    (hu : S ⊆ below f (f y)) (hx : x ∈ S) (hv : x ∈ V) : S ⊆ V :=
  hs.subset_left_of_subset_union h.left h.right disjoint_sdiff_right
    (fun _ hz => or_iff_not_imp_left.mpr fun hn => ⟨hu hz,hn⟩) ⟨x,hx,hv⟩

lemma reaches {a b : X} (h : Sides f V y) (hs : IsPreconnected S)
    (hu : S ⊆ below f (f y)) (ha : a ∈ S) (hb : b ∈ S) : a ∈ V ↔ b ∈ V :=
  ⟨fun h' => h.constant hs hu ha h' hb,fun h' => h.constant hs hu hb h' ha⟩

lemma contradiction (h : Sides f V y) (P : Prop)
    (he : ∀ᶠ z in 𝓝 y, z ∈ below f (f y) → (z ∈ V ↔ P)) : False := by
  obtain ⟨W,hW,ho,hy⟩ := mem_nhds_iff.mp he
  obtain ⟨a,ha,hv⟩ := mem_closure_iff.mp h.touchLeft W ho hy
  obtain ⟨b,hb,hu,hn⟩ := mem_closure_iff.mp h.touchRight W ho hy
  exact hn ((hW hb hu).mpr ((hW ha (h.sub hv)).mp hv))

end Sides

variable {n : ℕ} [ChartedSpace (E n) X] [IsManifold (𝓡 n) ∞ X]

lemma Sides.critical (h : Sides f V y) (hf : Smooth n f) : Critical n f y := by
  by_contra hn
  obtain ⟨U,ho,hy,⟨L⟩⟩ := LocalShift.at_regular hf hn
  obtain ⟨W,hW,J,hJ,hsub⟩ := mem_nhds_prod_iff.mp ((L.smooth y hy).and (L.change y hy))
  obtain ⟨d,hd,hb⟩ := nhds_basis_closedBall.mem_iff.mp hJ
  let T := Icc (-d) 0
  have hT : T ⊆ J := by
    intro t ht
    apply hb
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_le]
    exact ⟨ht.1,ht.2.trans hd.le⟩
  have h₁ : -d ∈ T := left_mem_Icc.mpr (neg_nonpos.mpr hd.le)
  have h₂ : 0 ∈ T := right_mem_Icc.mpr (neg_nonpos.mpr hd.le)
  let k (z : X) := L.go (z,-d)
  have hw := hsub (show (y,-d) ∈ W ×ˢ J from ⟨mem_of_mem_nhds hW,hT h₁⟩)
  have hc : ContinuousAt k y := hw.1.continuousAt.comp
    (f := fun z => (z,-d)) (continuous_id.prodMk continuous_const).continuousAt
  have hm : k y ∈ below f (f y) := hw.2.trans_lt (by dsimp;linarith)
  have he : ∀ᶠ z in 𝓝 y, k z ∈ V ↔ k y ∈ V := by
    by_cases hk : k y ∈ V
    · exact (hc.eventually (h.left.eventually_mem hk)).mono fun _ hz => iff_of_true hz hk
    exact (hc.eventually (h.right.eventually_mem ⟨hm,hk⟩)).mono fun _ hz => iff_of_false hz.2 hk
  apply h.contradiction (k y ∈ V)
  filter_upwards [hW,he,ho.mem_nhds hy] with z hz he' hz' hu
  let g (t : ℝ) := L.go (z,t)
  have hg : ContinuousOn g T := fun t ht =>
    ((hsub (show (z,t) ∈ W ×ˢ J from ⟨hz,hT ht⟩)).1.continuousAt.comp
      (f := fun u => (z,u)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hs : g '' T ⊆ below f (f y) := by
    rintro _ ⟨t,ht,rfl⟩
    have hh : f (g t) = f z + t := (hsub (show (z,t) ∈ W ×ˢ J from ⟨hz,hT ht⟩)).2
    exact hh.trans_lt ((add_le_of_nonpos_right ht.2).trans_lt hu)
  have h₀ : z ∈ g '' T := ⟨0,h₂,L.center z hz'⟩
  exact (h.reaches (isPreconnected_Icc.image _ hg) hs h₀
    (show k z ∈ g '' T from ⟨-d,h₁,rfl⟩)).trans he'


lemma minimum_critical (hf : Smooth n f) (h : IsLocalMin f x) : Critical n f x := by
  by_contra hn
  obtain ⟨U,_,hu,⟨L⟩⟩ := LocalShift.at_regular hf hn
  have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝[<] 0) (𝓝 (x,(0:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hs : ∀ᶠ q in 𝓝 (x,(0:ℝ)), f x ≤ f (L.go q) :=
    (L.smooth x hu).self_of_nhds.continuousAt.eventually (by rw [L.center x hu];exact h)
  obtain ⟨t,⟨he,hg⟩,hl⟩ := ((ht.eventually ((L.change x hu).and hs)).and
    (show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin)).exists
  exact hg.not_gt (he.trans_lt (add_lt_of_neg_right _ hl))

omit [IsManifold (𝓡 n) ∞ X] in
lemma minimum_iff (N : Normal n f x) : IsLocalMin f x ↔ N.index = 0 := by
  constructor
  · intro h
    by_contra hn
    let i : Fin N.index := ⟨0,Nat.pos_of_ne_zero hn⟩
    let v : E N.index := EuclideanSpace.single i (1:ℝ)
    have hv : v ≠ 0 := by simp [v]
    have ht : Tendsto (fun t : ℝ => (t • v,(0:E (n-N.index)))) (𝓝[>] 0) (𝓝 (0,0)) := by
      have hc : Continuous (fun t : ℝ => (t • v,(0:E (n-N.index)))) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have ha : ∀ᶠ z in 𝓝 (0 : ModelSpace n N.index), f x ≤ f (N.e.symm z) :=
      (N.e.toOpenPartialHomeomorph.symm.continuousAt N.target_zero).eventually (by
        change ∀ᶠ z in 𝓝 (N.e.symm 0), f x ≤ f z
        have he : N.e.symm 0 = x := (congrArg N.e.symm N.zero.symm).trans (N.e.left_inv N.mem)
        rw [he];exact h)
    obtain ⟨t,⟨he,hm⟩,hl⟩ := ((ht.eventually ((N.e.open_target.eventually_mem N.target_zero).and
      ha)).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
    have hh := hm.trans_eq (N.inv_formula he)
    simp [hl.ne',hv] at hh
  intro h
  filter_upwards [N.strict_min h] with z hz
  by_cases he : z = x
  · exact le_of_eq (congrArg f he.symm)
  exact (hz he).le

end TwoLink.External.Morse.Merge
