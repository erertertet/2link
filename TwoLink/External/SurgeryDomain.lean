module

public import TwoLink.External.SurgeryGroup
public import TwoLink.External.SurgeryTransfer

/-!
# Subspaces meeting both surgery tubes

The compact region and the exterior of the filling disks are each
realized as subspaces of the ambient manifold. For either one the
open complements of the two cores agree, with the same polar map.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Topology

variable {X A B U : Type} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace U] {p q : ℕ}

lemma lift_open {a : A → X} (ha : IsEmbedding a) {f : B → X}
    (hf : IsOpenEmbedding f) {g : B → A} (h : ∀ x, a (g x) = f x) : IsOpenEmbedding g := by
  have he : a ∘ g = f := funext h
  have hc : Continuous g := ha.continuous_iff.mpr (by rw [he]; exact hf.continuous)
  refine ⟨IsEmbedding.of_comp hc ha.continuous (by rw [he]; exact hf.isEmbedding),?_⟩
  rw [show range g = a ⁻¹' range f by
    rw [← he,range_comp,preimage_image_eq _ ha.injective]]
  exact hf.isOpen_range.preimage ha.continuous

variable [T2Space X] {T : Tube X p q}

/-- A subset containing the full tube before and after the operation. -/
structure Domain (T : Tube X p q) (A B : Type) [TopologicalSpace A] [TopologicalSpace B] where
  src : A → X
  dst : B → T.Result
  src_emb : IsEmbedding src
  dst_emb : IsEmbedding dst
  original : ∀ z, T.map z ∈ range src
  attached : ∀ z, T.insert z ∈ range dst
  match_off : ∀ x ∈ T.old, T.transfer x ∈ range dst ↔ x ∈ range src

namespace Domain

variable (D : Domain T A B)

def before : Tube A p q := by
  let f := fun z => D.src_emb.toHomeomorph.symm ⟨_,D.original z⟩
  exact ⟨f,lift_open D.src_emb T.emb fun z =>
    congrArg Subtype.val (D.src_emb.toHomeomorph.apply_symm_apply ⟨_,D.original z⟩)⟩

def after : Tube B q p := by
  let f := fun z => D.dst_emb.toHomeomorph.symm ⟨_,D.attached z⟩
  exact ⟨f,lift_open D.dst_emb T.insert_open fun z =>
    congrArg Subtype.val (D.dst_emb.toHomeomorph.apply_symm_apply ⟨_,D.attached z⟩)⟩

lemma before_spec (z : Patch p q) : D.src (D.before.map z) = T.map z :=
  congrArg Subtype.val (D.src_emb.toHomeomorph.apply_symm_apply ⟨_,D.original z⟩)

lemma after_spec (z : Patch q p) : D.dst (D.after.map z) = T.insert z :=
  congrArg Subtype.val (D.dst_emb.toHomeomorph.apply_symm_apply ⟨_,D.attached z⟩)

lemma before_core (x : A) : x ∈ range D.before.core ↔ D.src x ∈ range T.core := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,(D.before_spec _).symm⟩
  rintro ⟨a,h⟩
  exact ⟨a,D.src_emb.injective ((D.before_spec _).trans h)⟩

lemma after_core (y : B) : y ∈ range D.after.core ↔ D.dst y ∈ range T.belt := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,(D.after_spec _).symm⟩
  rintro ⟨a,h⟩
  exact ⟨a,D.dst_emb.injective ((D.after_spec _).trans h)⟩

variable {i : C(U,A)} (hi : IsOpenEmbedding i) (ho : range i = (range D.before.core)ᶜ)

include ho in
lemma off (x : U) : D.src (i x) ∈ T.old :=
  fun h => (show i x ∉ range D.before.core by rw [← mem_compl_iff,← ho]; exact mem_range_self _)
    ((D.before_core _).mpr h)

def next (x : U) : B := D.dst_emb.toHomeomorph.symm
  ⟨_,(D.match_off _ (D.off ho x)).mpr (mem_range_self (i x))⟩

theorem next_spec (x : U) : D.dst (D.next ho x) = T.transfer (D.src (i x)) :=
  congrArg Subtype.val (D.dst_emb.toHomeomorph.apply_symm_apply
    ⟨_,(D.match_off _ (D.off ho x)).mpr (mem_range_self (i x))⟩)

theorem next_range : range (D.next ho) = (range D.after.core)ᶜ := by
  ext y
  rw [mem_compl_iff,D.after_core,← mem_compl_iff,← T.keep_range]
  constructor
  · rintro ⟨x,rfl⟩
    rw [D.next_spec,T.transfer_eq (D.off ho x)]
    exact mem_range_self _
  rintro ⟨x,hx⟩
  have he : T.transfer x.val = D.dst y := (T.transfer_val _).trans hx
  obtain ⟨a,ha⟩ := (D.match_off _ x.property).mp ⟨y,he.symm⟩
  have hm : a ∈ range i := by
    rw [ho,mem_compl_iff,D.before_core,ha]
    exact x.property
  obtain ⟨u,rfl⟩ := hm
  exact ⟨u,D.dst_emb.injective (by rw [D.next_spec,ha,he])⟩

include hi in
theorem next_open : IsOpenEmbedding (D.next ho) := by
  have e : D.dst ∘ D.next ho = T.keep ∘ codRestrict (D.src ∘ i) T.old (D.off ho) :=
    funext fun x => (D.next_spec ho x).trans (T.transfer_eq (D.off ho x))
  have h : IsEmbedding (D.dst ∘ D.next ho) := by
    rw [e]
    exact T.keep_open.isEmbedding.comp ((D.src_emb.comp hi.isEmbedding).codRestrict _ _)
  refine ⟨IsEmbedding.of_comp (D.dst_emb.continuous_iff.mpr h.continuous)
    D.dst_emb.continuous h,?_⟩
  rw [D.next_range,show (range D.after.core)ᶜ = D.dst ⁻¹' range T.keep by
    ext y; rw [mem_preimage,T.keep_range,mem_compl_iff,mem_compl_iff,D.after_core]]
  exact T.keep_open.isOpen_range.preimage D.dst_emb.continuous

def other (hi : IsOpenEmbedding i) (ho : range i = (range D.before.core)ᶜ) : C(U,B) :=
  ⟨D.next ho,(D.next_open hi ho).continuous⟩

variable (hp : 2 ≤ p) (hq : 2 ≤ q)
include hi ho hp hq

theorem simple [SimplyConnectedSpace A] : SimplyConnectedSpace B := by
  have := D.before.exterior_simple ho hi hp hq
  exact D.after.fill_simple (i := D.other hi ho) (D.next_range ho) (D.next_open hi ho) hq
    (by omega)

theorem connected [PathConnectedSpace A] : PathConnectedSpace B := by
  have := D.before.exterior_connected ho hi (by omega) (by omega)
  exact D.after.fill_connected (i := D.other hi ho) (D.next_range ho) (by omega) (by omega)

/-- The two inclusion isomorphisms carry any marking through the surgery. -/
theorem group [PathConnectedSpace A] {L : Type} [TopologicalSpace L]
    {a : C(L,A)} {b : C(L,B)} (l : C(L,U)) (ha : i.comp l = a)
    (hb : (D.other hi ho).comp l = b) (x : L) :
    ∃ e : FundamentalGroup B (b x) ≃* FundamentalGroup A (a x),
      e.toMonoidHom.comp (FundamentalGroup.map b x) = FundamentalGroup.map a x := by
  subst a b
  have := D.before.exterior_connected ho hi (by omega) (by omega)
  let j := D.other hi ho
  let u := MulEquiv.ofBijective _ (D.before.exterior_group ho hi hp hq (l x))
  let v := MulEquiv.ofBijective _ (D.after.exterior_group (i := j) (D.next_range ho)
    (D.next_open hi ho) hq hp (l x))
  refine ⟨v.symm.trans u,MonoidHom.ext fun g => ?_⟩
  have he : FundamentalGroup.map (j.comp l) x g = v (FundamentalGroup.map l x g) := by
    rcases g with ⟨⟨p⟩⟩
    rfl
  change u (v.symm (FundamentalGroup.map (j.comp l) x g)) = _
  rw [he,v.symm_apply_apply]
  rcases g with ⟨⟨p⟩⟩
  rfl


omit hi ho hp hq

abbrev Punctured (D : Domain T A B) := {a : A // D.src a ∈ T.old}

def incl (D : Domain T A B) : C(D.Punctured,A) := ⟨Subtype.val,continuous_subtypeVal⟩

theorem incl_open : IsOpenEmbedding D.incl :=
  (T.old.isOpen.preimage D.src_emb.continuous).isOpenEmbedding_subtypeVal

theorem incl_range : range D.incl = (range D.before.core)ᶜ := by
  ext x
  rw [mem_compl_iff,D.before_core]
  exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

include D in
theorem simple_of_base [SimplyConnectedSpace A] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    SimplyConnectedSpace B :=
  D.simple D.incl_open D.incl_range hp hq

include D in
theorem connected_of_base [PathConnectedSpace A] (hp : 2 ≤ p) (hq : 2 ≤ q) :
    PathConnectedSpace B :=
  D.connected D.incl_open D.incl_range hp hq

theorem group_of_base [PathConnectedSpace A] (hp : 2 ≤ p) (hq : 2 ≤ q)
    {L : Type} [TopologicalSpace L] (a : C(L,A)) (b : C(L,B))
    (h : ∀ z, D.src (a z) ∈ T.old) (e : ∀ z, T.transfer (D.src (a z)) = D.dst (b z)) (x : L) :
    ∃ k : FundamentalGroup B (b x) ≃* FundamentalGroup A (a x),
      k.toMonoidHom.comp (FundamentalGroup.map b x) = FundamentalGroup.map a x := by
  let l : C(L,D.Punctured) := ⟨fun z => ⟨a z,h z⟩,a.continuous.subtype_mk _⟩
  refine D.group D.incl_open D.incl_range hp hq l rfl ?_ x
  exact ContinuousMap.ext fun z =>
    D.dst_emb.injective ((D.next_spec D.incl_range (l z)).trans (e z))

end Domain

def Tube.regionDomain (T : Tube X p q) {S : Set X} (hs : ∀ z, T.map z ∈ S) :
    Domain T (↥S) (↥(T.region S)) where
  src := Subtype.val
  dst := Subtype.val
  src_emb := IsEmbedding.subtypeVal
  dst_emb := IsEmbedding.subtypeVal
  original z := ⟨⟨_,hs z⟩,rfl⟩
  attached z := ⟨⟨_,Or.inr (mem_range_self z)⟩,rfl⟩
  match_off x hx := by
    rw [Subtype.range_coe,Subtype.range_coe]
    exact T.transfer_mem hs hx

end TwoLink.External.SurgerySpace
