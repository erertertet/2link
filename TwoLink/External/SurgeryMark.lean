module

public import TwoLink.External.SurgeryRegion
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Piecewise

/-!
# Extending a marking over a surgery

A nullhomotopy on the core lets us replace a map on the old tube by
one constant on a smaller tube. It then extends over the belt sphere
with no change outside the given product neighborhood.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Filter Topology
open scoped Topology unitInterval Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p q : ℕ}

lemma continuous_within_chart {f : X → Y} {g : Y → Z}
    (hf : IsOpenEmbedding f) {s : Set Y} {x : X}
    (h : ContinuousOn (g ∘ f) (f ⁻¹' s)) (hx : f x ∈ s) : ContinuousWithinAt g s (f x) := by
  rw [ContinuousWithinAt,← hf.map_nhdsWithin_preimage_eq,tendsto_map'_iff]
  exact h _ hx

namespace Tube

variable (T : Tube X p q) {S : Set X} (hs : ∀ z, T.map z ∈ S)
  (f : X → Z) (hf : ContinuousOn f S) (c : Z) (H : C(I × Sphere p,Z))
  (h₀ : ∀ x, H (0,x) = f (T.core x)) (h₁ : ∀ x, H (1,x) = c)

def clock (r : ℝ) : I := projIcc 0 1 zero_le_one (2 - 2*r)
def scale (r : ℝ) : ℝ := (projIcc 0 1 zero_le_one (r-1) : ℝ)

def alter (z : Patch p q) : Z :=
  if ‖z.2‖ ≤ 1 then H (clock ‖z.2‖,z.1)
  else f (T.map (z.1,scale ‖z.2‖ • z.2))

include hs hf h₀ in
theorem alter_continuous : Continuous (T.alter f H) := by
  have ha : Continuous clock := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous scale := continuous_subtypeVal.comp (continuous_projIcc.comp (by fun_prop))
  have hu : Continuous (f ∘ T.map) :=
    continuousOn_univ.mp (hf.comp T.emb.continuous.continuousOn fun x _ => hs x)
  apply Continuous.if
  · intro z hz
    have he : ‖z.2‖ = 1 := frontier_le_subset_eq continuous_snd.norm continuous_const hz
    have hcl : clock 1 = 0 := projIcc_of_le_left _ (by norm_num)
    have hsc : scale 1 = 0 := by
      unfold scale
      rw [projIcc_of_le_left _ (by norm_num : (1:ℝ)-1 ≤ 0)]
    rw [he,hcl,hsc,zero_smul,h₀]
    rfl
  · exact H.continuous.comp ((ha.comp continuous_snd.norm).prodMk continuous_fst)
  exact hu.comp (continuous_fst.prodMk ((hb.comp continuous_snd.norm).smul continuous_snd))

include h₁ in
theorem alter_near {z : Patch p q} (hz : ‖z.2‖ ≤ 1/2) : T.alter f H z = c := by
  have he : clock ‖z.2‖ = 1 := projIcc_of_right_le _ (by linarith)
  rw [alter,ite_eq_left (by linarith : ‖z.2‖ ≤ 1),he,h₁]

theorem alter_far {z : Patch p q} (hz : 2 ≤ ‖z.2‖) :
    T.alter f H z = f (T.map z) := by
  have he : scale ‖z.2‖ = 1 := by
    unfold scale
    rw [projIcc_of_right_le _ (by linarith : (1:ℝ) ≤ ‖z.2‖ - 1)]
  rw [alter,ite_eq_right (by linarith : ¬ ‖z.2‖ ≤ 1),he,one_smul]

include hs hf h₀ h₁ in
theorem dual_continuous : Continuous (T.alter f H ∘ (flip : Patch q p → Patch p q)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 = 0
  · apply (continuousAt_const (y := c)).congr_of_eventuallyEq
    have he : ‖z.2‖ < 1/2 := by rw [hz,norm_zero]; norm_num
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds he] with y hy
    apply T.alter_near f c H h₁
    rw [norm_flip]
    exact le_of_lt hy
  exact (T.alter_continuous hs f hf H h₀).continuousAt.comp (flip_smooth hz).continuousAt

def revised (x : X) : Z :=
  if x ∈ range T.map then T.alter f H (T.coord.symm x) else f x

lemma revised_map (z : Patch p q) : T.revised f H (T.map z) = T.alter f H z := by
  rw [revised,ite_eq_left (mem_range_self _),T.coord_left]

variable [T2Space X]

include hs hf h₀ in
theorem revised_continuous : ContinuousOn (T.revised f H) S := by
  intro x hx
  by_cases hm : x ∈ range T.map
  · obtain ⟨z,rfl⟩ := hm
    refine continuous_within_chart T.emb ?_ hx
    rw [show T.revised f H ∘ T.map = T.alter f H from funext (T.revised_map f H)]
    exact (T.alter_continuous hs f hf H h₀).continuousOn
  have h (y) (hy : y ∉ T.map '' (univ ×ˢ Metric.closedBall 0 2)) : T.revised f H y = f y := by
    by_cases hy' : y ∈ range T.map
    · obtain ⟨z,rfl⟩ := hy'
      rw [T.revised_map]
      apply T.alter_far
      exact le_of_not_gt fun h => hy ⟨z,⟨mem_univ _,Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact h.le)⟩,rfl⟩
    rw [revised,ite_eq_right hy']
  have hnk : x ∈ (T.map '' (univ ×ˢ Metric.closedBall 0 2))ᶜ :=
    fun ⟨z,_,he⟩ => hm ⟨z,he⟩
  apply (hf x hx).congr_of_eventuallyEq _ (h _ hnk)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((T.closed_cylinder 2).isOpen_compl.mem_nhds hnk)] with y hy
  exact h _ hy

def modified : T.Result → Z :=
  OpenJoin.descend T.exchange (T.revised f H ∘ Subtype.val) (T.alter f H ∘ flip)

lemma modified_keep (x : T.old) : T.modified f H (T.keep x) = T.revised f H x.val := rfl

lemma modified_insert (z : Patch q p) : T.modified f H (T.insert z) = T.alter f H (flip z) := by
  apply OpenJoin.descend_right
  intro x hx
  have he := T.coord_right (T.source.mp hx)
  have hn : (T.coord.symm x.val).2 ≠ 0 := hx.2.2
  change T.revised f H x.val = T.alter f H (flip (T.exchange x))
  rw [T.exchange_eq,flip_flip hn,← T.revised_map,he]

include hs hf h₀ h₁ in
theorem modified_continuous : ContinuousOn (T.modified f H) (T.region S) := by
  intro y hy
  rcases T.cover y with ⟨x,rfl⟩|⟨z,rfl⟩
  · refine continuous_within_chart T.keep_open ?_ hy
    rw [T.keep_preimage hs]
    exact (T.revised_continuous hs f hf H h₀).comp continuous_subtypeVal.continuousOn
      (mapsTo_preimage _ _)
  · refine continuous_within_chart T.insert_open ?_ hy
    rw [show T.modified f H ∘ T.insert = T.alter f H ∘ flip from funext (T.modified_insert f H)]
    exact (T.dual_continuous hs f hf c H h₀ h₁).continuousOn

include hs in
theorem modified_frontier {x : X} (hx : x ∈ frontier S) :
    T.modified f H (T.transfer x) = f x := by
  have hn : x ∉ range T.map := by
    rintro ⟨z,rfl⟩
    exact hx.2 (T.map_interior hs z)
  rw [T.transfer_eq (T.frontier_old hs hx),T.modified_keep,Subtype.coe_mk,revised,ite_eq_right hn]

def coreIn (h : ∀ z, T.map z ∈ S) : C(Sphere p,↥S) :=
  ⟨fun a => ⟨T.core a,h (a,0)⟩,
    (T.emb.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- A marking on a compact domain transports over surgery as soon as its
restriction to the old core is nullhomotopic. The boundary remains fixed. -/
theorem extend_map (g : C(↥S,Z)) (h : ∃ z,
    ContinuousMap.Homotopic (g.comp (T.coreIn hs)) (ContinuousMap.const (Sphere p) z)) :
    ∃ k : C(↥(T.region S),Z), ∀ (x : ↥S) (y : ↥(T.region S)), x.val ∈ frontier S →
      T.transfer x.val = y.val → k y = g x := by
  obtain ⟨z,⟨K⟩⟩ := h
  let f : X → Z := fun x => if hx : x ∈ S then g ⟨x,hx⟩ else z
  have he (x : ↥S) : f x.val = g x := by simp only [f,dite_eq_left x.property]
  have hf : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict,show S.domRestrict f = g from funext he]
    exact g.continuous
  have h₀ (a : Sphere p) : K (0,a) = f (T.core a) :=
    (K.map_zero_left a).trans (he (T.coreIn hs a)).symm
  have hm := T.modified_continuous hs f hf z K.toContinuousMap h₀ K.map_one_left
  refine ⟨⟨_,continuousOn_iff_continuous_domRestrict.mp hm⟩,fun x y hx hy => ?_⟩
  change T.modified f K.toContinuousMap y.val = _
  rw [← hy,T.modified_frontier hs _ _ hx,he]

end Tube
end TwoLink.External.SurgerySpace
