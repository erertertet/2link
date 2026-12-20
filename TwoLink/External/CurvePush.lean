module

public import TwoLink.External.CurveSmooth

/-!
# Transport of two-sided circles and the differential crossing condition
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  [TopologicalSpace Y] [ChartedSpace (E 2) Y] (T U : Tube X)

def TransverseAt (p : X) : Prop :=
  Bijective (mfderiv (𝓡 2) 𝓘(ℝ,ℝ × ℝ) (fun z => (T.scalar z,U.scalar z)) p)

def Transverse : Prop := ∀ p ∈ T.trace ∩ U.trace, T.TransverseAt U p

variable (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ Y)

def push : Tube Y where
  map := D ∘ T.map
  emb := D.toHomeomorph.isOpenEmbedding.comp T.emb

@[simp] lemma push_map (z : Sphere 1 × ℝ) : (T.push D).map z = D (T.map z) := rfl

@[simp] lemma push_core (a : Sphere 1) : (T.push D).core a = D (T.core a) := rfl

lemma push_trace : (T.push D).trace = D '' T.trace := range_comp D T.core

@[simp] lemma mem_push_trace (x : X) : D x ∈ (T.push D).trace ↔ x ∈ T.trace := by
  rw [push_trace]
  exact D.injective.mem_set_image

lemma push_range : range (T.push D).map = D '' range T.map := range_comp D T.map

@[simp] lemma mem_push_range (x : X) : D x ∈ range (T.push D).map ↔ x ∈ range T.map := by
  rw [push_range]
  exact D.injective.mem_set_image

lemma push_scalar {x : X} (hx : x ∈ range T.map) :
    (T.push D).scalar (D x) = T.scalar x := by
  obtain ⟨⟨a,t⟩,rfl⟩ := hx
  rw [← push_map,scalar_map,scalar_map]

lemma Smooth.push {T : Tube X} (h : T.Smooth) : (T.push D).Smooth :=
  fun z => (h z).comp _ _ (D.isLocalDiffeomorph _)

lemma CrossingAt.push {T U : Tube X} {p : X} (h : T.CrossingAt U p)
    (hp : p ∈ T.trace ∩ U.trace) : (T.push D).CrossingAt (U.push D) (D p) := by
  obtain ⟨e,hs,he⟩ := h
  let c := D.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hc : D p ∈ c.source := ⟨mem_univ _,by
    change D.symm (D p) ∈ e.source
    rwa [D.symm_apply_apply]⟩
  refine ⟨c,hc,?_⟩
  have hd := D.symm.continuous.continuousAt (x := D p) |>.tendsto
  rw [D.symm_apply_apply] at hd
  filter_upwards [hd.eventually he,hd.eventually (T.emb.isOpen_range.mem_nhds (T.trace_subset hp.1)),
    hd.eventually (U.emb.isOpen_range.mem_nhds (U.trace_subset hp.2))] with y hy ht hu
  change e (D.symm y) = _
  rw [hy,← T.push_scalar D ht,← U.push_scalar D hu,D.apply_symm_apply]

lemma Crosses.push {T U : Tube X} (h : T.Crosses U) : (T.push D).Crosses (U.push D) := by
  intro y hy
  obtain ⟨x,rfl⟩ := D.surjective y
  change D x ∈ (T.push D).trace ∩ (U.push D).trace at hy
  rw [mem_inter_iff,mem_push_trace,mem_push_trace] at hy
  exact (h x hy).push D hy

end TwoLink.External.Curve.Tube
