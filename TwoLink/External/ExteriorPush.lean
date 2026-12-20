module

public import TwoLink.External.ExteriorLocal

/-!
# A deformation supported in a product chart

Every compact set of possible inputs gives a compact set containing
all possible outputs. At a point of the deleted locus an output limit
must already belong to the input set, and the cutoff must vanish there.
This allows successive charts to overlap without any compatibility of
their normal coordinates.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Exterior

open scoped unitInterval Topology
open Function Set Filter Metric Topology

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {O : Set X}

/-- A local change fixing a basepoint, with control on compact closures. -/
def Push (O : Set X) (a : O) (U : Set X) : Prop :=
  ∃ f : C(O,O), (ContinuousMap.id O).HomotopicRel f {a} ∧
    ∀ K : Set X, IsCompact K → ∃ K' : Set X, IsCompact K' ∧
      (∀ y : O, y.val ∈ K → (f y).val ∈ K') ∧ K' \ O ⊆ K \ U

structure Chart (O : Set X) (M : Type) [TopologicalSpace M] where
  S : Set M
  r : ℝ
  pos : 0 < r
  map : Body S r → X
  emb : IsOpenEmbedding map
  inhabited : Nonempty (Body S r)
  off : ∀ p, map p ∈ O ↔ p.val.2 ≠ 0

namespace Chart

variable (C : Chart O M)

def coord : OpenPartialHomeomorph (Body C.S C.r) X :=
  let _ := C.inhabited
  C.emb.toOpenPartialHomeomorph C.map

lemma coord_target : C.coord.target = range C.map := by
  let _ := C.inhabited
  exact C.emb.toOpenPartialHomeomorph_target C.map

lemma coord_right {x : X} (hx : x ∈ range C.map) : C.map (C.coord.symm x) = x := by
  apply C.coord.right_inv
  rwa [C.coord_target]

lemma off_axis {x : O} (hx : x.val ∈ range C.map) :
    (C.coord.symm x.val).val.2 ≠ 0 :=
  (C.off _).mp ((C.coord_right hx).symm ▸ x.property)

def moved (t : I) (x : X) (d : Sphere 1) : X :=
  C.map (move C.pos t (C.coord.symm x) d)

open Classical in
def step (w : C(X,I)) (t : I) (x : O) : X :=
  if x.val ∈ range C.map then
    C.moved (t * w x.val) x.val (dir (C.coord.symm x.val).val.2)
  else x.val

lemma step_zero {w : C(X,I)} {t : I} {x : O} (h : t * w x.val = 0) :
    C.step w t x = x.val := by
  unfold step
  split
  · next hx =>
    rw [h,moved,move_zero,C.coord_right hx]
  · rfl

lemma step_off (w : C(X,I)) (t : I) (x : O) : C.step w t x ∈ O := by
  unfold step
  split
  · next hx =>
    apply (C.off _).mpr
    intro h
    exact C.off_axis hx (move_axis C.pos h).2.1
  · exact x.property

lemma moved_continuous {t : I} {x : X} {d : Sphere 1} (hx : x ∈ range C.map) :
    ContinuousAt (fun z : I × X × Sphere 1 => C.moved z.1 z.2.1 z.2.2) (t,x,d) := by
  have hc := C.coord.symm.continuousAt
    (show x ∈ C.coord.target by rwa [C.coord_target])
  have hu : ContinuousAt (fun z : I × X × Sphere 1 => C.coord.symm z.2.1) (t,x,d) :=
    hc.comp (f := fun z : I × X × Sphere 1 => z.2.1) (by fun_prop)
  exact C.emb.continuous.continuousAt.comp
    ((move_continuous C.pos).continuousAt.comp
      (continuousAt_fst.prodMk (hu.prodMk (by fun_prop))))

variable {w : C(X,I)} {D : Set X}

lemma step_continuous (hd : IsClosed D) (hs : D ⊆ range C.map) (hw : ∀ x ∉ D, w x = 0) :
    Continuous (fun z : I × O => C.step w z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  have hv : Continuous (fun z : I × O => z.2.val) := continuous_snd.subtypeVal
  by_cases hx : x.val ∈ range C.map
  · have hc := C.coord.symm.continuousAt
      (show x.val ∈ C.coord.target by rwa [C.coord_target])
    have hq : ContinuousAt (fun z : I × O => (C.coord.symm z.2.val).val.2) (t,x) :=
      (continuous_snd.comp continuous_subtypeVal).continuousAt.comp
        (hc.comp (x := (t,x)) (f := fun z : I × O => z.2.val) hv.continuousAt)
    have hu := (dir_continuous (C.off_axis hx)).comp (x := (t,x))
      (f := fun z : I × O => (C.coord.symm z.2.val).val.2) hq
    have ht : Continuous (fun z : I × O => z.1 * w z.2.val) := by fun_prop
    have hf := (C.moved_continuous (t := t * w x.val)
      (d := dir (C.coord.symm x.val).val.2) hx).comp (x := (t,x))
      (f := fun z : I × O => (z.1 * w z.2.val,z.2.val,dir (C.coord.symm z.2.val).val.2))
      (ht.continuousAt.prodMk (hv.continuousAt.prodMk hu))
    apply hf.congr
    filter_upwards [hv.continuousAt.eventually (C.emb.isOpen_range.mem_nhds hx)] with z hz
    change z.2.val ∈ range C.map at hz
    simp only [comp_apply,step,ite_eq_left hz]
  · have hn : x.val ∉ D := fun h => hx (hs h)
    apply hv.continuousAt.congr
    filter_upwards [hv.continuousAt.eventually (hd.isOpen_compl.mem_nhds hn)] with z hz
    exact (C.step_zero (w := w) (x := z.2) (t := z.1) (by rw [hw _ hz,mul_zero])).symm

lemma endpoint_compact (hd : IsClosed D) (hs : D ⊆ range C.map) (hw : ∀ x ∉ D, w x = 0)
    (K : Set X) (hK : IsCompact K) :
    ∃ K' : Set X, IsCompact K' ∧
      (∀ y : O, y.val ∈ K → C.step w 1 y ∈ K') ∧ K' \ O ⊆ K \ {x | w x ≠ 0} := by
  let A := K ∩ {x | w x = 0}
  let B := (K ∩ D) ×ˢ (univ : Set (Sphere 1))
  let f (p : X × Sphere 1) := C.moved (w p.1) p.1 p.2
  have ha : IsCompact A := hK.inter_right (isClosed_eq w.continuous continuous_const)
  have hb : IsCompact B := (hK.inter_right hd).prod isCompact_univ
  have hf : ContinuousOn f B := by
    rintro ⟨x,a⟩ hx
    have hg := C.moved_continuous (t := w x) (d := a) (hs hx.1.2)
    exact (hg.comp (x := (x,a)) (f := fun p : X × Sphere 1 => (w p.1,p.1,p.2)) (by fun_prop)).continuousWithinAt
  refine ⟨A ∪ f '' B,ha.union (hb.image_of_continuousOn hf),?_,?_⟩
  · intro y hy
    by_cases hw₁ : w y.val = 0
    · rw [C.step_zero (by rw [hw₁,mul_zero])]
      exact Or.inl ⟨hy,hw₁⟩
    · have hD : y.val ∈ D := by_contra fun h => hw₁ (hw _ h)
      right
      refine ⟨(y.val,dir (C.coord.symm y.val).val.2),⟨⟨hy,hD⟩,mem_univ _⟩,?_⟩
      simp only [f,step,ite_eq_left (hs hD),one_mul]
  · rintro y ⟨h,hy⟩
    rcases h with h | ⟨⟨x,a⟩,hx,rfl⟩
    · exact ⟨h.1,fun hn => hn h.2⟩
    · have hn : (move C.pos (w x) (C.coord.symm x) a).val.2 = 0 :=
        not_ne_iff.mp fun h => hy ((C.off _).mpr h)
      obtain ⟨hw₀,_,he⟩ := move_axis C.pos hn
      have hfx : f (x,a) = x := (congrArg C.map he).trans (C.coord_right (hs hx.1.2))
      rw [hfx]
      exact ⟨hx.1.1,fun hn => hn hw₀⟩

theorem push (hd : IsClosed D) (hs : D ⊆ range C.map) (hw : ∀ x ∉ D, w x = 0)
    {a : O} (ha : w a.val = 0) : Push O a {x | w x ≠ 0} := by
  let H (z : I × O) : O := ⟨C.step w z.1 z.2,C.step_off w z.1 z.2⟩
  have hH : Continuous H := (C.step_continuous hd hs hw).subtype_mk _
  let f : C(O,O) := ⟨fun x => H (1,x),hH.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f,⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun x => Subtype.ext (C.step_zero (zero_mul _))
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩,C.endpoint_compact hd hs hw⟩
  intro t x hx
  obtain rfl := mem_singleton_iff.mp hx
  exact Subtype.ext (C.step_zero (t := t) (by rw [ha,mul_zero]))

theorem exists_push [T2Space X] [CompactSpace X] {x : X} (hx : x ∉ O)
    (hp : x ∈ range C.map) (a : O) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Push O a U := by
  have hn : x ∉ ({a.val} : Set X) := fun h => hx ((mem_singleton_iff.mp h).symm ▸ a.property)
  have ho := C.emb.isOpen_range.sdiff (isClosed_singleton (x := a.val))
  obtain ⟨b,hb,hk,hs,h⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr ⟨hp,hn⟩)
  let w : C(X,I) := ⟨fun y => ⟨b y,h y⟩,b.continuous.subtype_mk _⟩
  have hz (y) (hy : y ∉ tsupport b) : w y = 0 :=
    Subtype.ext (show b y = 0 from image_eq_zero_of_notMem_tsupport hy)
  have ha : w a.val = 0 := hz _ fun h => (hs h).2 (mem_singleton _)
  have hw : w x ≠ 0 := by
    intro he
    have h₁ : b x = 1 := hb (mem_singleton _)
    have h₀ : b x = 0 := congrArg Subtype.val he
    exact one_ne_zero (h₁.symm.trans h₀)
  exact ⟨_,isOpen_ne_fun w.continuous continuous_const,hw,
    C.push hk.isClosed (hs.trans sdiff_subset) hz ha⟩

end Chart

end TwoLink.External.Exterior
