module

public import TwoLink.External.Sphere
public import TwoLink.External.VKTransport

/-!
# Trivializing discrete transition functions

A path inside one chart transports a fiber coordinate by comparing it
with the coordinates at its endpoints. Discreteness makes this independent
of the chart. On a simply connected space transport from a fixed point
then gives the required compatible local functions.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.VK

open scoped Topology unitInterval

variable {X G ι : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G] [DiscreteTopology G]

theorem discrete_trivial [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (g : ι → ι → X → G) (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x) :
    ∃ b : ι → X → G, (∀ i, ContinuousOn (b i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → g i j x * b j x = b i x := by
  classical
  choose idx hi using fun x => hc x
  let B (i : ι) (x : X) := g i (idx x) x
  have hB (i j : ι) (x : X) (hx : x ∈ U i) (hy : x ∈ U j) :
      g i j x * B j x = B i x := hm i j _ x hx hy (hi x)
  let w (p : C(I,X)) :=
    if h : ∃ i, Set.range p ⊆ U i then (B h.choose (p 1))⁻¹ * B h.choose (p 0) else 1
  have hw (i : ι) (p : C(I,X)) (hp : Set.range p ⊆ U i) :
      w p = (B i (p 1))⁻¹ * B i (p 0) := by
    have h : ∃ j, Set.range p ⊆ U j := ⟨i,hp⟩
    rw [show w p = _ from dite_eq_left h]
    let j := h.choose
    have hj : Set.range p ⊆ U j := h.choose_spec
    have hh := (hg i j).comp_continuous p.continuous fun t =>
      ⟨hp ⟨t,rfl⟩,hj ⟨t,rfl⟩⟩
    have he : g i j (p 0) = g i j (p 1) :=
      isPreconnected_univ.constant hh.continuousOn (Set.mem_univ 0) (Set.mem_univ 1)
    rw [← hB i j _ (hp ⟨1,rfl⟩) (hj ⟨1,rfl⟩), ← hB i j _ (hp ⟨0,rfl⟩) (hj ⟨0,rfl⟩), he]
    simp [j,mul_assoc]
  let W : LocalRule U G := {
    weight := w
    unit := by
      intro x
      rw [hw (idx x) _ (Set.range_subset_iff.mpr fun _ => hi x)]
      exact inv_mul_cancel _
    square := by
      intro i F h
      have hr (a : I) := hw i (row F a) (Set.range_subset_iff.mpr fun t => h ⟨(a,t),rfl⟩)
      have hc (a : I) := hw i (col F a) (Set.range_subset_iff.mpr fun t => h ⟨(t,a),rfl⟩)
      rw [hr,hr,hc,hc]
      simp [row,col,mul_assoc] }
  let T := W.transport ho hc
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  let p := PathConnectedSpace.somePath o
  let b (i : ι) (x : X) := B i x * T.val (p x)
  refine ⟨b,?_,?_⟩
  · intro i x hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := b i x)).congr_of_eventuallyEq
    filter_upwards [((ho i).pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)]
      with y hy
    obtain ⟨q,hq⟩ := hy
    have hval : T.val q = (B i y)⁻¹ * B i x := by
      rw [show T.val q = _ from W.transport_eq ho hc i q (Set.range_subset_iff.mpr hq)]
      exact (hw i q.toContinuousMap (Set.range_subset_iff.mpr hq)).trans (by
        simp only [Path.coe_toContinuousMap,q.source,q.target])
    have ht := T.homotopic (SimplyConnectedSpace.paths_homotopic (p y) ((p x).trans q))
    rw [T.trans,hval] at ht
    simp [b,ht,mul_assoc]
  · intro i j x hx hy
    rw [show b j x = _ from rfl,← mul_assoc,hB i j x hx hy]

theorem discrete_link {m : ℕ}
    (U : ι → Set (Fin m × Sphere 2)) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (g : ι → ι → Fin m × Sphere 2 → G) (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x) :
    ∃ b : ι → Fin m × Sphere 2 → G, (∀ i, ContinuousOn (b i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → g i j x * b j x = b i x := by
  have := simplyConnected_sphere (n := 2) le_rfl
  have : LocallyPathConnectedSpace (Sphere 2) :=
    ChartedSpace.locallyPathConnectedSpace (E 2) _
  have h (l : Fin m) := discrete_trivial (fun i => Prod.mk l ⁻¹' U i)
    (fun i => (ho i).preimage (continuous_const.prodMk continuous_id))
    (fun x => hc (l,x)) (fun i j => g i j ∘ Prod.mk l)
    (fun i j => (hg i j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => h)) (fun i j k x => hm i j k (l,x))
  choose b hb hm' using h
  refine ⟨fun i x => b x.1 i x.2,?_,fun i j x => hm' x.1 i j x.2⟩
  intro i x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_prod_of_discrete_left.mpr
  exact (hb x.1 i).continuousAt
    (((ho i).preimage (continuous_const.prodMk continuous_id)).mem_nhds hx)

end TwoLink.External.VK
