module

public import TwoLink.External.GPEnd

/-!
# A simply connected open thickening of the cobordism

Adjoin the two outer half-collars in the given completion. Contracting
the negative parameters to zero is a deformation retraction to the
original compact region. All points off the region retract to an end.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Collar

open Set Topology Ambient External.GP
open scoped unitInterval Classical

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] (V : Cobordism X)

def extended : Set V.Y := interior V.region ∪ (range V.incoming.c ∪ range V.outgoing.c)

theorem open_extended : IsOpen (extended V) :=
  isOpen_interior.union ((collar_open V.incoming).isOpen_range.union
    (collar_open V.outgoing).isOpen_range)

theorem subset_extended : V.region ⊆ extended V := by
  intro y hy
  by_cases h : y ∈ interior V.region
  · exact Or.inl h
  have hf : y ∈ frontier V.region := ⟨subset_closure hy,h⟩
  rw [V.boundary] at hf
  right
  rcases hf with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact Or.inl ⟨(x,0),rfl⟩
  exact Or.inr ⟨(x,0),rfl⟩

abbrev M := ↥(extended V)

def into : C(V.Space,M V) := .inclusion (subset_extended V)

lemma into_val (x : V.Space) : (into V x).val = x.val := rfl

lemma into_range : range (into V) = Subtype.val ⁻¹' V.region := by
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x.val,h⟩,rfl⟩⟩

theorem into_compact : IsCompact (range (into V)) := by
  let := isCompact_iff_compactSpace.mp V.compact
  exact isCompact_range (into V).continuous

theorem locallyPathConnected : LocallyPathConnectedSpace (M V) := by
  let := ChartedSpace.locallyPathConnectedSpace (E 5) V.Y
  exact (open_extended V).locallyPathConnectedSpace

variable [Nonempty X]

def coords (c : EndCollar X V.region) : OpenPartialHomeomorph V.Y (X × ℝ) :=
  ((collar_open c).toOpenPartialHomeomorph c.c).symm

theorem coords_source (c : EndCollar X V.region) : (coords V c).source = range c.c :=
  IsOpenEmbedding.toOpenPartialHomeomorph_target _ (collar_open c)

theorem coords_apply (c : EndCollar X V.region) (p : X × ℝ) :
    coords V c (c.c p) = p := by
  apply ((collar_open c).toOpenPartialHomeomorph c.c).left_inv
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact mem_univ _

def adjust (t : I) (s : ℝ) : ℝ := max s (t.val * s)

lemma adjust_of_nonneg (t : I) {s : ℝ} (hs : 0 ≤ s) : adjust t s = s :=
  max_eq_left (mul_le_of_le_one_left hs t.property.2)

lemma adjust_zero (s : ℝ) : adjust 0 s = max s 0 := by
  change max s (0*s) = _
  rw [zero_mul]

lemma adjust_one (s : ℝ) : adjust 1 s = s := by
  change max s (1*s) = _
  rw [one_mul,max_self]

def travel (c : EndCollar X V.region) (p : I × V.Y) : V.Y :=
  let q := coords V c p.2
  c.c (q.1,adjust p.1 q.2)

lemma travel_c (c : EndCollar X V.region) (t : I) (p : X × ℝ) :
    travel V c (t,c.c p) = c.c (p.1,adjust t p.2) := by
  simp only [travel,coords_apply]

lemma travel_continuous (c : EndCollar X V.region) :
    ContinuousOn (travel V c) (Prod.snd ⁻¹' range c.c) := by
  let a (z : I × (X × ℝ)) := (z.2.1,adjust z.1 z.2.2)
  have ha : Continuous a := by unfold a adjust; fun_prop
  have hc : ContinuousOn (coords V c) (range c.c) :=
    (coords_source V c) ▸ (coords V c).continuousOn
  exact ((collar_open c).continuous.comp ha).comp_continuousOn
    (continuous_fst.continuousOn.prodMk (hc.comp continuous_snd.continuousOn (fun _ h => h)))

def move (p : I × V.Y) : V.Y :=
  if p.2 ∈ range V.incoming.c then travel V V.incoming p
  else if p.2 ∈ range V.outgoing.c then travel V V.outgoing p else p.2

lemma move_incoming (t : I) (p : X × ℝ) :
    move V (t,V.incoming.c p) = V.incoming.c (p.1,adjust t p.2) := by
  rw [move,ite_eq_left (mem_range_self p),travel_c]

lemma move_outgoing (t : I) (p : X × ℝ) :
    move V (t,V.outgoing.c p) = V.outgoing.c (p.1,adjust t p.2) := by
  rw [move,ite_eq_right (disjoint_left.mp V.separate.symm (mem_range_self p)),
    ite_eq_left (mem_range_self p),travel_c]

lemma move_fixed (t : I) {x : V.Y} (hx : x ∈ V.region) : move V (t,x) = x := by
  by_cases h : x ∈ range V.incoming.c
  · obtain ⟨⟨a,s⟩,rfl⟩ := h
    rw [move_incoming,adjust_of_nonneg t ((V.incoming.inside a s).mp hx)]
  by_cases k : x ∈ range V.outgoing.c
  · obtain ⟨⟨a,s⟩,rfl⟩ := k
    rw [move_outgoing,adjust_of_nonneg t ((V.outgoing.inside a s).mp hx)]
  rw [move,ite_eq_right h,ite_eq_right k]

lemma move_continuous : ContinuousOn (move V) (Prod.snd ⁻¹' extended V) := by
  have h₁ : ContinuousOn (move V) (Prod.snd ⁻¹' interior V.region) :=
    continuous_snd.continuousOn.congr (fun p h => move_fixed V p.1 (interior_subset h))
  have h₂ : ContinuousOn (move V) (Prod.snd ⁻¹' range V.incoming.c) := by
    apply (travel_continuous V V.incoming).congr
    intro p h
    exact ite_eq_left h
  have h₃ : ContinuousOn (move V) (Prod.snd ⁻¹' range V.outgoing.c) := by
    apply (travel_continuous V V.outgoing).congr
    intro p h
    change p.2 ∈ range V.outgoing.c at h
    rw [move,ite_eq_right (disjoint_left.mp V.separate.symm h),ite_eq_left h]
  have hu := (collar_open V.incoming).isOpen_range.preimage
    (continuous_snd (X := I))
  have hv := (collar_open V.outgoing).isOpen_range.preimage
    (continuous_snd (X := I))
  exact h₁.union_of_isOpen (h₂.union_of_isOpen h₃ hu hv)
    (isOpen_interior.preimage continuous_snd) (hu.union hv)

lemma move_mem (t : I) (x : M V) : move V (t,x.val) ∈ extended V := by
  rcases x.property with h|⟨p,hp⟩|⟨p,hp⟩
  · rw [move_fixed V t (interior_subset h)]
    exact x.property
  · rw [← hp,move_incoming]
    exact Or.inr (Or.inl (mem_range_self _))
  rw [← hp,move_outgoing]
  exact Or.inr (Or.inr (mem_range_self _))

lemma move_zero (x : M V) : move V (0,x.val) ∈ V.region := by
  rcases x.property with h|⟨p,hp⟩|⟨p,hp⟩
  · rw [move_fixed V 0 (interior_subset h)]
    exact interior_subset h
  · rw [← hp,move_incoming,adjust_zero]
    exact (V.incoming.inside _ _).mpr (le_max_right _ _)
  rw [← hp,move_outgoing,adjust_zero]
  exact (V.outgoing.inside _ _).mpr (le_max_right _ _)

lemma move_one (x : M V) : move V (1,x.val) = x.val := by
  rcases x.property with h|⟨p,hp⟩|⟨p,hp⟩
  · exact move_fixed V 1 (interior_subset h)
  · rw [← hp,move_incoming,adjust_one]
  rw [← hp,move_outgoing,adjust_one]

def retract : C(M V,V.Space) :=
  ⟨fun x => ⟨move V (0,x.val),move_zero V x⟩,
    ((move_continuous V).comp_continuous
      (continuous_const.prodMk continuous_subtypeVal) (fun x => x.property)).subtype_mk _⟩

theorem retract_into (x : V.Space) : retract V (into V x) = x :=
  Subtype.ext (move_fixed V 0 x.property)

theorem retract_incoming {x : M V} {a : X} {t : ℝ}
    (h : x.val = V.incoming.c (a,t)) (ht : t ≤ 0) :
    retract V x = V.incoming.endMap a := by
  apply Subtype.ext
  change move V (0,x.val) = V.incoming.c (a,0)
  rw [h,move_incoming,adjust_zero,max_eq_right ht]

theorem retract_outgoing {x : M V} {a : X} {t : ℝ}
    (h : x.val = V.outgoing.c (a,t)) (ht : t ≤ 0) :
    retract V x = V.outgoing.endMap a := by
  apply Subtype.ext
  change move V (0,x.val) = V.outgoing.c (a,0)
  rw [h,move_outgoing,adjust_zero,max_eq_right ht]

theorem retract_off {x : M V} (hx : x ∉ range (into V)) :
    (retract V x).val ∈ frontier V.region := by
  rw [into_range] at hx
  change x.val ∉ V.region at hx
  rw [V.boundary]
  rcases x.property with h|⟨⟨a,t⟩,he⟩|⟨⟨a,t⟩,he⟩
  · exact (hx (interior_subset h)).elim
  · have ht : t ≤ 0 := le_of_not_ge (fun h => hx (he ▸ (V.incoming.inside a t).mpr h))
    rw [retract_incoming V he.symm ht]
    exact Or.inl ⟨a,rfl⟩
  have ht : t ≤ 0 := le_of_not_ge (fun h => hx (he ▸ (V.outgoing.inside a t).mpr h))
  rw [retract_outgoing V he.symm ht]
  exact Or.inr ⟨a,rfl⟩

def deformation : ContinuousMap.Homotopy ((into V).comp (retract V)) (.id (M V)) :=
  ⟨⟨fun p => ⟨_,move_mem V p.1 p.2⟩,
    ((move_continuous V).comp_continuous
      (continuous_fst.prodMk continuous_snd.subtypeVal) (fun p => p.2.property)).subtype_mk _⟩,
    fun _ => rfl,fun x => Subtype.ext (move_one V x)⟩

def equivalence : ContinuousMap.HomotopyEquiv (M V) V.Space where
  toFun := retract V
  invFun := into V
  left_inv := ⟨deformation V⟩
  right_inv := by
    rw [show (retract V).comp (into V) = .id V.Space from ContinuousMap.ext (retract_into V)]

theorem simplyConnected : SimplyConnectedSpace (M V) := by
  let := V.simple
  exact (equivalence V).simplyConnectedSpace

end TwoLink.Singular.Collar
