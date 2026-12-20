module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Gluing two open charts

We glue along an open partial homeomorphism. The normal form of a
point is either a point in the left chart or a point in the right chart
off the overlap. No choice of a representative is needed when defining
maps out of the space.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.OpenJoin

open Set Topology TopologicalSpace Filter
open scoped Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (e : OpenPartialHomeomorph X Y)

inductive Space (e : OpenPartialHomeomorph X Y)
  | old (x : X)
  | fresh (y : Y) (hy : y ∉ e.target)

def left (x : X) : Space e := .old x
def right (y : Y) : Space e :=
  if hy : y ∈ e.target then .old (e.symm y) else .fresh y hy

lemma left_inj : Function.Injective (left e) := fun _ _ h => Space.old.inj h

lemma right_inj : Function.Injective (right e) := by
  intro x y h
  unfold right at h
  split_ifs at h with hx hy hy
  · exact e.symm.injOn hx hy (Space.old.inj h)
  · exact Space.fresh.inj h

lemma glue {x : X} (hx : x ∈ e.source) : left e x = right e (e x) := by
  rw [right,dite_eq_left (e.map_source hx),e.left_inv hx]
  rfl

lemma glue_symm {y : Y} (hy : y ∈ e.target) : right e y = left e (e.symm y) := by
  rw [right,dite_eq_left hy]
  rfl

theorem left_eq_right {x : X} {y : Y} :
    left e x = right e y ↔ x ∈ e.source ∧ e x = y := by
  constructor
  · intro h
    by_cases hy : y ∈ e.target
    · rw [glue_symm e hy] at h
      rw [left_inj e h]
      exact ⟨e.map_target hy,e.right_inv hy⟩
    rw [right,dite_eq_right hy] at h
    cases h
  rintro ⟨hx,rfl⟩
  exact glue e hx

theorem right_eq_left {x : X} {y : Y} :
    right e y = left e x ↔ y ∈ e.target ∧ e.symm y = x := by
  rw [eq_comm,left_eq_right]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨e.map_source h,e.left_inv h⟩
  rintro ⟨h,rfl⟩
  exact ⟨e.map_target h,e.right_inv h⟩

lemma cover (z : Space e) : z ∈ range (left e) ∨ z ∈ range (right e) := by
  cases z with
  | old x => exact Or.inl ⟨x,rfl⟩
  | fresh y hy => exact Or.inr ⟨y,by rw [right,dite_eq_right hy]⟩

lemma preimage_left (s : Set Y) :
    left e ⁻¹' (right e '' s) = e.source ∩ e ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨hx,rfl⟩ := (left_eq_right e).mp h.symm
    exact ⟨hx,hy⟩
  exact fun h => ⟨e x,h.2,(glue e h.1).symm⟩

lemma preimage_right (s : Set X) :
    right e ⁻¹' (left e '' s) = e.target ∩ e.symm ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨hx,rfl⟩ := (right_eq_left e).mp h.symm
    exact ⟨hx,hy⟩
  exact fun h => ⟨e.symm x,h.2,(glue_symm e h.1).symm⟩

instance : TopologicalSpace (Space e) :=
  TopologicalSpace.coinduced (left e) inferInstance ⊔
    TopologicalSpace.coinduced (right e) inferInstance

lemma open_iff {s : Set (Space e)} : IsOpen s ↔
    IsOpen (left e ⁻¹' s) ∧ IsOpen (right e ⁻¹' s) := Iff.rfl

theorem left_open : IsOpenEmbedding (left e) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr (fun _ h => ((open_iff e).mp h).1)
  · exact left_inj e
  intro s hs
  rw [open_iff,preimage_right,preimage_image_eq _ (left_inj e)]
  exact ⟨hs,e.isOpen_inter_preimage_symm hs⟩

theorem right_open : IsOpenEmbedding (right e) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr (fun _ h => ((open_iff e).mp h).2)
  · exact right_inj e
  intro s hs
  rw [open_iff,preimage_left,preimage_image_eq _ (right_inj e)]
  exact ⟨e.isOpen_inter_preimage hs,hs⟩

theorem continuous_iff {f : Space e → Z} :
    Continuous f ↔ Continuous (f ∘ left e) ∧ Continuous (f ∘ right e) := by
  constructor
  · exact fun h => ⟨h.comp (left_open e).continuous,h.comp (right_open e).continuous⟩
  rintro ⟨h,k⟩
  exact continuous_def.mpr fun _ hs => (open_iff e).mpr ⟨hs.preimage h,hs.preimage k⟩

def descend (f : X → Z) (g : Y → Z) : Space e → Z
  | .old x => f x
  | .fresh y _ => g y

omit [TopologicalSpace Z] in
@[simp] lemma descend_left (f : X → Z) (g : Y → Z) (x : X) :
    descend e f g (left e x) = f x := rfl

omit [TopologicalSpace Z] in
lemma descend_right {f : X → Z} {g : Y → Z}
    (h : ∀ x ∈ e.source, f x = g (e x)) (y : Y) : descend e f g (right e y) = g y := by
  by_cases hy : y ∈ e.target
  · rw [glue_symm e hy,descend_left,h _ (e.map_target hy),e.right_inv hy]
  rw [right,dite_eq_right hy]
  rfl

theorem descend_continuous {f : X → Z} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ e.source, f x = g (e x)) :
    Continuous (descend e f g) := by
  refine (continuous_iff e).mpr ⟨hf,?_⟩
  rw [show descend e f g ∘ right e = g from funext (descend_right e h)]
  exact hg

theorem openQuotient : IsOpenQuotientMap (Sum.elim (left e) (right e)) := by
  refine ⟨?_,(left_open e).continuous.sumElim (right_open e).continuous,
    (left_open e).isOpenMap.sumElim (right_open e).isOpenMap⟩
  intro z
  rcases cover e z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr y,rfl⟩

instance [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (Space e) := (openQuotient e).secondCountableTopology

private def Apart (p q : Space e) : Prop :=
  ∃ U V, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V

private theorem same_chart {W : Type} [TopologicalSpace W] [T2Space W]
    {f : W → Space e} (hf : IsOpenEmbedding f) {x y : W} (hne : f x ≠ f y) :
    Apart e (f x) (f y) := by
  obtain ⟨U,V,hu,hv,hx,hy,h⟩ := t2_separation (mt (congrArg f) hne)
  exact ⟨f '' U,f '' V,hf.isOpenMap _ hu,hf.isOpenMap _ hv,mem_image_of_mem _ hx,
    mem_image_of_mem _ hy,disjoint_image_image (fun _ hr _ hs he =>
      disjoint_left.mp h hr (hf.injective he ▸ hs))⟩

/-- Only old points and new points lying outside the transition chart
can cause a failure of separation. -/
theorem hausdorff [T2Space X] [T2Space Y]
    (sep : ∀ x ∉ e.source, ∀ y ∉ e.target, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ z ∈ U, z ∈ e.source → e z ∉ V) : T2Space (Space e) := by
  have mixed {x : X} {y : Y} (h : left e x ≠ right e y) : Apart e (left e x) (right e y) := by
    by_cases hx : x ∈ e.source
    · rw [glue e hx] at h ⊢
      exact same_chart e (right_open e) h
    by_cases hy : y ∈ e.target
    · rw [glue_symm e hy] at h ⊢
      exact same_chart e (left_open e) h
    obtain ⟨U,hU,V,hV,k⟩ := sep x hx y hy
    refine ⟨_,_,(left_open e).isOpenMap _ isOpen_interior,(right_open e).isOpenMap _ isOpen_interior,
      mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hU),
      mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hV),
      disjoint_image_image ?_⟩
    intro a ha b hb he
    obtain ⟨hu,rfl⟩ := (left_eq_right e).mp he
    exact k _ (interior_subset ha) hu (interior_subset hb)
  apply (t2Space_iff _).mpr
  intro p q h
  rcases cover e p with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases cover e q with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact same_chart e (left_open e) h
  · exact mixed h
  · obtain ⟨u,v,hu,hv,hy,hx,k⟩ := mixed (Ne.symm h)
    exact ⟨v,u,hv,hu,hx,hy,k.symm⟩
  · exact same_chart e (right_open e) h

end TwoLink.External.OpenJoin
