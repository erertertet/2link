module

public import TwoLink.External.DiagThom

/-!
# The slice of a diagonal class

Fixing the first coordinate induces a split injection on the fourth
homology of the punctured chart. The relative boundary map therefore
detects exactly the local fundamental classes on a vertical slice.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set
open Singular.Product (vertical)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {U O : Set X} {V P : Set Y}

theorem inside_map (f : C(X,Y)) (h : MapsTo f U V) {z : Chain n X} (hz : Inside U z) :
    Inside V (push n f z) := by
  apply On.push_of
  rintro σ hσ _ ⟨x,rfl⟩
  exact h (hz σ hσ (mem_range_self x))

theorem cycles_map (f : C(X,Y)) (h : MapsTo f U V) (ho : MapsTo f O P)
    {z : Chain (n+1) X} (hz : z ∈ cycles (n+1) O U) :
    push (n+1) f z ∈ cycles (n+1) P V := by
  refine ⟨inside_map f h hz.1,mem_relative.mpr ?_⟩
  rw [d_push]
  exact inside_map f ho (mem_relative.mp hz.2)

theorem boundaryClass_map (f : C(X,Y)) (g : C(↥(U ∩ O),↥(V ∩ P)))
    (he : ∀ t, (g t).val = f t.val) (z : cycles (n+1) O U)
    (hz : push (n+1) f z.val ∈ cycles (n+1) P V) :
    boundaryClass n P V ⟨_,hz⟩ = Ambient.push n g (boundaryClass n O U z) := by
  obtain ⟨a,ha,hx⟩ := boundaryClass_spec z
  refine boundaryClass_eq _ _ ?_ (hx.push g)
  have eq : (ContinuousMap.subtypeVal _).comp g = f.comp (.subtypeVal _) :=
    ContinuousMap.ext he
  change push n _ (push n g a) = d n (push (n+1) f z.val)
  rw [← push_comp,eq,push_comp,ha,d_push]

namespace Chart

variable {c : Chart X} {x : X}

def slice (hx : x ∈ c.U) : C(↥(c.U ∩ {x}ᶜ),c.punctured) :=
  ⟨fun y => ⟨(x,y.val),⟨hx,y.property.1⟩,fun h => y.property.2 (Eq.symm h)⟩,
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _⟩

def retract (hx : x ∈ c.U) : C(c.punctured,↥(c.U ∩ {x}ᶜ)) :=
  let p : c.U := ⟨x,hx⟩
  let q (z : c.punctured) := c.difference.symm (p,(c.difference z).2)
  have hq : Continuous q := c.difference.symm.continuous.comp
    (continuous_const.prodMk c.difference.continuous.snd)
  ⟨fun z => ⟨(q z).val.2,(q z).property.1.2,fun h => (q z).property.2 (Eq.symm h)⟩,
    hq.subtypeVal.snd.subtype_mk _⟩

lemma retract_slice (hx : x ∈ c.U) (t : ↥(c.U ∩ {x}ᶜ)) :
    retract hx (slice hx t) = t := by
  apply Subtype.ext
  change (c.difference.symm (c.difference (slice hx t))).val.2 = t.val
  rw [c.difference.symm_apply_apply]
  rfl

lemma slice_cycles (hx : x ∈ c.U) {z : Chain 5 X} (hz : z ∈ cycles 5 ({x}ᶜ) c.U) :
    push 5 (vertical x) z ∈ cycles 5 (off X) c.sq :=
  cycles_map (U := c.U) (O := {x}ᶜ) (V := c.sq) (P := off X)
    (vertical x) (fun _ hy => ⟨hx,hy⟩) (fun _ hy e => hy (Eq.symm e)) hz

lemma slice_bounds (hx : x ∈ c.U) {z : Chain 5 X} (hz : z ∈ cycles 5 ({x}ᶜ) c.U) :
    push 5 (vertical x) z ∈ bounds 5 (off X) c.sq ↔ z ∈ bounds 5 ({x}ᶜ) c.U := by
  let a : cycles 5 ({x}ᶜ) c.U := ⟨z,hz⟩
  let b : cycles 5 (off X) c.sq := ⟨_,slice_cycles hx hz⟩
  change b.val ∈ _ ↔ a.val ∈ _
  rw [← boundaryClass_bounds b,← boundaryClass_bounds a]
  have he : boundaryClass 4 (off X) c.sq b =
      Ambient.push 4 (slice hx) (boundaryClass 4 ({x}ᶜ) c.U a) :=
    boundaryClass_map (vertical x) (slice hx) (fun _ => rfl) a b.property
  rw [he]
  constructor
  · intro h
    rw [← Ambient.push_split 4 (slice hx) (retract hx) (retract_slice hx)
      (boundaryClass 4 ({x}ᶜ) c.U a),h,map_zero]
  · intro h
    rw [h,map_zero]

end Chart

theorem IsThom.slice_zero_iff {f : Weight 5 (X × X)} (hf : IsThom f)
    (c : Chart X) {x : X} (hx : x ∈ c.U) {z : Chain 5 X}
    (hz : z ∈ cycles 5 ({x}ᶜ) c.U) :
    f (push 5 (vertical x) z) = 0 ↔ z ∈ bounds 5 ({x}ᶜ) c.U :=
  (hf.zero_iff c (Chart.slice_cycles hx hz)).trans (Chart.slice_bounds hx hz)

end TwoLink.External.Diag
