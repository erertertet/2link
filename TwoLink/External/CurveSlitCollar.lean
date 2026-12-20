module

public import TwoLink.External.CurveSlit

/-!
# Removing a slit that joins two boundary circles

The two sides of the slit communicate in a narrow collar of its first
endpoint. A punctured circle is connected, so the slit cannot separate
points previously joined off both circles.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X]

lemma Tube.strip (U : Tube X) {W : Set X} (hW : IsOpen W) (h : U.trace ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Sphere 1, ∀ u ∈ Ioo (-r) r, U.map (a,u) ∈ W := by
  have hsub : (univ : Set (Sphere 1)) ×ˢ {(0:ℝ)} ⊆ U.map ⁻¹' W := by
    rintro ⟨a,u⟩ ⟨_,hu⟩
    change u = 0 at hu
    exact hu.symm ▸ h (U.core_mem a)
  obtain ⟨A,B,_,hB,ha,hb,hs⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hW.preimage U.emb.continuous) hsub
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hb (mem_singleton 0)))
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hr'
  exact ⟨r,hr,fun a _ hu => hs ⟨ha (mem_univ a),hr' hu⟩⟩

namespace Slit

variable [T2Space X] {U : Tube X} {γ : ℝ → X} {a : Sphere 1} {W : Set X} {L : ℝ}

lemma strip (hγ : Continuous γ) (hW : IsOpen W) (hw : U.trace ⊆ W)
    (hm : MapsTo γ (Ioo 0 L) (W ∩ U.traceᶜ)) (h₁ : γ L ∉ U.trace)
    (ha : ∀ᶠ t in 𝓝 0, γ t = U.map (a,t)) :
    ∃ r : ℝ, 0 < r ∧ MapsTo U.map ({a}ᶜ ×ˢ Ioo 0 r) (off γ L (W ∩ U.traceᶜ)) := by
  obtain ⟨B,hB,ho,h₀⟩ := _root_.mem_nhds_iff.mp ha
  let K := γ '' (Icc 0 L ∩ Bᶜ)
  have hk : IsCompact K := (isCompact_Icc.inter_right ho.isClosed_compl).image hγ
  have hsub : U.trace ⊆ W \ K := by
    intro z hz
    refine ⟨hw hz,?_⟩
    rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    have hp : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact ht' h₀)
    rcases ht.2.lt_or_eq with he|rfl
    · exact (hm (show t ∈ Ioo 0 L from ⟨hp,he⟩)).2 hz
    · exact h₁ hz
  obtain ⟨r,hr,hr'⟩ := U.strip (hW.sdiff hk.isClosed) hsub
  refine ⟨r,hr,?_⟩
  rintro ⟨x,u⟩ ⟨hx,hu⟩
  change u ∈ Ioo 0 r at hu
  have hz := hr' x u ⟨by linarith [hu.1],hu.2⟩
  refine ⟨⟨hz.1,fun h => hu.1.ne' (U.map_trace_iff.mp h)⟩,?_⟩
  rintro ⟨t,ht,he⟩
  by_cases h : t ∈ B
  · exact hx (congrArg Prod.fst (U.emb.injective (he.symm.trans (hB h))))
  · exact hz.2 ⟨t,⟨ht,h⟩,he⟩

lemma stable_point {α : Type} {f : X → α} (hγ : Continuous γ)
    (hW : IsOpen W) (hw : U.trace ⊆ W) (hL : 0 < L)
    (hm : MapsTo γ (Ioo 0 L) (W ∩ U.traceᶜ)) (h₁ : γ L ∉ U.trace)
    (ha : ∀ᶠ t in 𝓝 0, γ t = U.map (a,t))
    (hf : LocalOn (off γ L (W ∩ U.traceᶜ)) f) :
    ∃ u ∈ Ioo 0 L, Stable (off γ L (W ∩ U.traceᶜ)) f (γ u) := by
  obtain ⟨r,hr,hsub⟩ := strip hγ hW hw hm h₁ ha
  obtain ⟨l,u,⟨hl,hu⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  let d := min (min r L) u
  have hd : 0 < d := lt_min (lt_min hr hL) hu
  obtain ⟨t,ht,ht'⟩ := exists_between hd
  have hm' := (hf.mono hsub.image_subset)
  have hc := ((sphereChart a).isPathConnected.isConnected.isPreconnected.prod
    (isPreconnected_Ioo (a := 0) (b := r))).image U.map U.emb.continuous.continuousOn
  have ht₁ := lt_min_iff.mp ht'
  have ht₂ := lt_min_iff.mp ht₁.1
  have hn : (-a) ∈ ({a}ᶜ : Set (Sphere 1)) := (ne_neg_of_mem_unit_sphere ℝ a).symm
  refine ⟨t,⟨ht,ht₂.2⟩,f (U.map (-a,t)),?_⟩
  rw [show γ t = U.map (a,t) from he ⟨hl.trans ht,ht₁.2⟩]
  filter_upwards [U.emb.isOpenMap.image_mem_nhds
    (prod_mem_nhds (univ_mem : (univ : Set (Sphere 1)) ∈ 𝓝 a)
      (Ioo_mem_nhds ht ht'))] with z hz hR
  obtain ⟨⟨x,v⟩,⟨_,hv⟩,rfl⟩ := hz
  change v ∈ Ioo 0 d at hv
  have hv₁ := lt_min_iff.mp hv.2
  have hv₂ := lt_min_iff.mp hv₁.1
  have hx : x ∈ ({a}ᶜ : Set (Sphere 1)) := by
    intro h
    obtain rfl := eq_of_mem_singleton h
    exact hR.2 ⟨v,⟨hv.1.le,hv₂.2.le⟩,he ⟨hl.trans hv.1,hv₁.2⟩⟩
  exact hm'.constant hc (mem_image_of_mem _ ⟨hx,hv.1,hv₂.1⟩)
    (mem_image_of_mem _ ⟨hn,ht,ht₂.1⟩)


variable [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]

theorem bypass (hγ : ∀ u, RegularAt γ u) (hi : InjOn γ (Icc 0 L))
    (hW : IsOpen W) (hw : U.trace ⊆ W) (hL : 0 < L)
    (hm : MapsTo γ (Ioo 0 L) (W ∩ U.traceᶜ)) (h₁ : γ L ∉ U.trace)
    (he : γ L ∉ W) (ha : ∀ᶠ t in 𝓝 0, γ t = U.map (a,t)) {x y : X}
    (hx : x ∈ off γ L (W ∩ U.traceᶜ)) (hy : y ∈ off γ L (W ∩ U.traceᶜ))
    (hj : JoinedIn (W ∩ U.traceᶜ) x y) : JoinedIn (off γ L (W ∩ U.traceᶜ)) x y := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (E 2) X
  let R := off γ L (W ∩ U.traceᶜ)
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hγ x).1.continuousAt
  have ho := hW.inter U.open_compl
  have hR : IsOpen R := ho.sdiff (isCompact_Icc.image hg).isClosed
  have hf : LocalOn R (pathComponentIn R) := by
    intro z hz
    filter_upwards [(hR.pathComponentIn z).mem_nhds (mem_pathComponentIn_self hz)]
      with t ht _
    exact pathComponentIn_congr ht
  have h₀ : γ 0 ∉ W ∩ U.traceᶜ := fun h => h.2 ⟨a,ha.self_of_nhds.symm⟩
  obtain ⟨f,hf',hs⟩ := extension hγ hi ho hm h₀ (fun h => he h.1) hf
    (stable_point hg hW hw hL hm h₁ ha hf)
  have hxy : pathComponentIn R x = pathComponentIn R y :=
    (hs hx).symm.trans ((hf'.joined hx.1 hj).trans (hs hy))
  change y ∈ pathComponentIn R x
  rw [hxy]
  exact mem_pathComponentIn_self hy

end Slit
end TwoLink.External.Curve
