module

public import TwoLink.External.LocalCochain

/-!
# Descent from two open sets

If a closed local cochain on the first open set is zero on the
intersection, extend it by zero on the other side. A global primitive
simultaneously solves both local equations. Applied to the coboundary of
an edge function this constructs the degree-one connecting map.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LocalCochain

open Set Filter Topology
open scoped Classical

variable {X Y B ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup B]

def EqualNear (s : Set X) (c d : X → X → X → B) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, c u v w = d u v w

variable {s t : Set X} {b : X → X → B} {c d : X → X → X → B}

lemma Primitive.replace (h : Primitive s c b) (he : EqualNear t c d) (ht : t ⊆ s) :
    Primitive t d b := by
  intro x hx
  obtain ⟨U,hU,e⟩ := h x (ht hx)
  obtain ⟨V,hV,f⟩ := he x hx
  exact ⟨_,inter_mem hU hV,fun a ha y hy z hz =>
    (e _ ha.1 _ hy.1 _ hz.1).trans (f _ ha.2 _ hy.2 _ hz.2)⟩

lemma Closed.replace (h : Closed s c) (he : EqualNear s d c) : Closed s d := by
  intro p hp
  obtain ⟨U,hU,e⟩ := h _ hp
  obtain ⟨V,hV,f⟩ := he _ hp
  refine ⟨_,inter_mem hU hV,fun w hw x hx y hy z hz => ?_⟩
  rw [f _ hw.2 _ hx.2 _ hy.2,f _ hw.2 _ hy.2 _ hz.2,
    f _ hx.2 _ hy.2 _ hz.2,f _ hw.2 _ hx.2 _ hz.2]
  exact e _ hw.1 _ hx.1 _ hy.1 _ hz.1

theorem descend [NormalSpace X] (van : Vanishes X B)
    (hs : IsOpen s) (ht : IsOpen t) (cover : ∀ x, x ∈ s ∨ x ∈ t)
    (hc : Closed s c) (he : EqualNear (s ∩ t) c 0) :
    ∃ a, Primitive s c a ∧ Primitive t 0 a := by
  obtain ⟨W,left,right⟩ := selector hs ht cover
  let k := fun x y z => if x ∈ W then c x y z else 0
  have ks : EqualNear s k c := by
    intro x hx
    by_cases h : x ∈ t
    · obtain ⟨U,hU,e⟩ := he x ⟨hx,h⟩
      refine ⟨U,hU,fun u hu v hv w hw => ?_⟩
      exact ite_eq_left_iff.mpr (fun _ => (e _ hu _ hv _ hw).symm)
    exact ⟨_,left x h,fun _ hu _ _ _ _ => ite_eq_left hu⟩
  have kt : EqualNear t k 0 := by
    intro x hx
    by_cases h : x ∈ s
    · obtain ⟨U,hU,e⟩ := he x ⟨h,hx⟩
      exact ⟨U,hU,fun u hu v hv w hw => ite_eq_right_iff.mpr (fun _ => e _ hu _ hv _ hw)⟩
    exact ⟨_,right x h,fun _ hu _ _ _ _ => ite_eq_right hu⟩
  have cz : Closed t (0 : X → X → X → B) :=
    fun _ _ => ⟨_,univ_mem,fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨a,ha⟩ := van k (fun x _ => (cover x).elim ((hc.replace ks) x) ((cz.replace kt) x))
  exact ⟨a,ha.replace ks (subset_univ _),ha.replace kt (subset_univ _)⟩

theorem exact_of_overlap [NormalSpace X] (van : Vanishes X B)
    (hs : IsOpen s) (ht : IsOpen t) (cover : ∀ x, x ∈ s ∨ x ∈ t)
    (hc : Closed s c) (he : Exact (s ∩ t) c) : Exact s c := by
  obtain ⟨b,hb⟩ := he
  have h : Closed s (c - δ b) := by
    intro p hp
    obtain ⟨U,hU,e⟩ := hc p hp
    exact ⟨U,hU,e.sub (tetra_δ U b)⟩
  have eq : EqualNear (s ∩ t) (c - δ b) 0 := by
    intro p hp
    obtain ⟨U,hU,e⟩ := hb p hp
    refine ⟨U,hU,fun x hx y hy z hz => ?_⟩
    simp only [Pi.sub_apply,Pi.zero_apply,e x hx y hy z hz,sub_self]
  obtain ⟨a,ha,_⟩ := descend van hs ht cover h eq
  refine ⟨a + b,fun p hp => ?_⟩
  obtain ⟨U,hU,e⟩ := ha p hp
  refine ⟨U,hU,fun x hx y hy z hz => ?_⟩
  have h' : δ a x y z = c x y z - δ b x y z := e x hx y hy z hz
  rw [← sub_add_cancel (c x y z) (δ b x y z),← h']
  simp only [δ,Pi.add_apply]
  abel

omit [TopologicalSpace Y] [TopologicalSpace X] in
theorem extend_edges (f : ι → Y → X) (inj : ∀ i, Function.Injective (f i))
    (hd : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (a : ι → Y → Y → B) : ∃ b : X → X → B, ∀ i x y, b (f i x) (f i y) = a i x y := by
  let g (p : ι × Y × Y) := (f p.1 p.2.1, f p.1 p.2.2)
  have hg : Function.Injective g := by
    rintro ⟨i,x,y⟩ ⟨j,u,v⟩ h
    have h₁ : f i x = f j u := congrArg Prod.fst h
    have hij : i = j := Classical.byContradiction fun ne =>
      disjoint_left.mp (hd ne) ⟨x,h₁⟩ ⟨u,rfl⟩
    subst j
    exact Prod.ext rfl (Prod.ext (inj i h₁) (inj i (congrArg Prod.snd h)))
  let b := Function.extend g (fun p => a p.1 p.2.1 p.2.2) 0
  exact ⟨fun x y => b (x,y), fun i x y => hg.extend_apply _ _ (i,x,y)⟩

theorem exact_on_union (f : ι → Y → X) (ho : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (cover : ∀ x ∈ s, ∃ i, x ∈ range (f i))
    (he : ∀ i, Exact univ (fun x y z => c (f i x) (f i y) (f i z))) : Exact s c := by
  choose a ha using he
  obtain ⟨b,hb⟩ := extend_edges f (fun i => (ho i).injective) hd a
  refine ⟨b,fun p hp => ?_⟩
  obtain ⟨i,x,rfl⟩ := cover p hp
  obtain ⟨U,hU,h⟩ := ha i x (mem_univ _)
  refine ⟨_,(ho i).image_mem_nhds.mpr hU,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [δ,hb,hb,hb]
  exact h _ hu _ hv _ hw

theorem exact_on_open [NormalSpace X] (van : Vanishes X B)
    (hs : IsOpen s) (ht : IsOpen t) (cover : ∀ x, x ∈ s ∨ x ∈ t)
    (f : ι → Y → s) (ho : ∀ i, IsOpenEmbedding (f i))
    (hd : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
    (cov : ∀ x : s, x.val ∈ t → ∃ i, x ∈ range (f i))
    (a : s → s → s → B) (ha : Closed univ a)
    (he : ∀ i, Exact univ (fun x y z => a (f i x) (f i y) (f i z))) : Exact univ a := by
  let u : s → X := Subtype.val
  have hu : IsOpenEmbedding u := hs.isOpenEmbedding_subtypeVal
  have h : Exact (u ⁻¹' t) a := exact_on_union f ho hd cov he
  have hc : ∃ c : X → X → X → B, ∀ x y z : s, c (u x) (u y) (u z) = a x y z := by
    let c (x y z : X) := if hx : x ∈ s then if hy : y ∈ s then if hz : z ∈ s then
      a ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ else 0 else 0 else 0
    exact ⟨c,fun x y z => by simp [c,u,x.property,y.property,z.property]⟩
  obtain ⟨k,hk⟩ := hc
  have closed : Closed s k := by
    intro x hx
    obtain ⟨U,hU,e⟩ := ha ⟨x,hx⟩ (mem_univ _)
    refine ⟨_,hu.image_mem_nhds.mpr hU,?_⟩
    rintro _ ⟨w,hw,rfl⟩ _ ⟨r,hr,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [hk,hk,hk,hk]
    exact e _ hw _ hr _ hy _ hz
  obtain ⟨b,hb⟩ := h
  obtain ⟨g,hg⟩ := extend_edges (fun _ : Unit => u) (fun _ => hu.injective)
    (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim) (fun _ => b)
  have overlap : Exact (s ∩ t) k := by
    refine ⟨g,fun x hx => ?_⟩
    obtain ⟨U,hU,e⟩ := hb ⟨x,hx.1⟩ hx.2
    refine ⟨_,hu.image_mem_nhds.mpr hU,?_⟩
    rintro _ ⟨r,hr,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [δ,hg (),hg (),hg (),hk]
    exact e _ hr _ hy _ hz
  obtain ⟨d,hd⟩ := exact_of_overlap van hs ht cover closed overlap
  refine ⟨fun x y => d (u x) (u y),fun p _ => ?_⟩
  obtain ⟨U,hU,e⟩ := hd (u p) p.property
  refine ⟨_,hu.continuous.continuousAt.preimage_mem_nhds hU,fun x hx y hy z hz => ?_⟩
  exact (e (u x) hx (u y) hy (u z) hz).trans (hk x y z)

end TwoLink.External.LocalCochain
