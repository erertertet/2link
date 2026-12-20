module

public import TwoLink.External.DiagPatch

/-!
# Descent of relative rational functionals

Assume that lower relative homology vanishes on every open set.
Compatible local functionals glue uniquely on relative cycles.
The final extension from cycles to all chains uses the divisibility
of the additive group of rational numbers.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set
open scoped Classical

variable {X ι : Type} [TopologicalSpace X] {n : ℕ} {O U V W : Set X}
    {f g : Weight n X} {S : ι → Set X} {p : ι → Weight n X}

theorem agree_local (hl : Lower n O) (hf : Valid O W f) (hg : Valid O W g)
    (ho : ∀ i, IsOpen (S i)) (hs : ∀ i, S i ⊆ W)
    (hc : ∀ x ∈ W, ∃ i, x ∈ S i) (ha : ∀ i, Agrees O (S i) f g) : Agrees O W f g := by
  have ht : cycles n O W ≤ (f - g).ker := by
    apply local_le hl _ ho hs hc
    · intro i z hz
      exact sub_eq_zero.mpr (ha i _ hz)
    · intro z hz
      exact sub_eq_zero.mpr ((show f z = 0 from hf hz).trans (show g z = 0 from hg hz).symm)
  exact fun _ hz => sub_eq_zero.mp (ht hz)

theorem agree_near (hl : Lower n O) (hf : Valid O W f) (hg : Valid O W g)
    (h : ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ Agrees O V f g) : Agrees O W f g := by
  choose R ho hx hs ha using fun x : W => h x.val x.property
  exact agree_local hl hf hg ho hs (fun x h => ⟨⟨x,h⟩,hx _⟩) ha

structure Extends (O : Set X) (S : ι → Set X) (p : ι → Weight n X) (U : Set X)
    (f : Weight n X) : Prop where
  valid : Valid O U f
  agrees : ∀ i, Agrees O (U ∩ S i) f (p i)

theorem Extends.overlap (hl : Lower n O) (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (hu : IsOpen U) (hv : IsOpen V) (hf : Extends O S p U f) (hg : Extends O S p V g) :
    Agrees O (U ∩ V) f g := by
  apply agree_near hl (hf.valid.mono inter_subset_left) (hg.valid.mono inter_subset_right)
  intro x hx
  obtain ⟨i,hi⟩ := hc x
  refine ⟨(U ∩ V) ∩ S i,(hu.inter hv).inter (ho i),⟨hx,hi⟩,inter_subset_left,?_⟩
  exact ((hf.agrees i).mono (inter_subset_inter inter_subset_left Subset.rfl)).trans
    ((hg.agrees i).symm.mono (inter_subset_inter inter_subset_right Subset.rfl))

theorem Extends.union (hl : Lower n O) (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (hp : ∀ i, Valid O (S i) (p i)) (hu : IsOpen U) (hv : IsOpen V)
    (hf : Extends O S p U f) (hg : Extends O S p V g) :
    ∃ r, Extends O S p (U ∪ V) r := by
  obtain ⟨r,hr,h₁,h₂⟩ := patch hu hv hf.valid hg.valid (hf.overlap hl ho hc hu hv hg)
  refine ⟨r,hr,fun i => ?_⟩
  have hV := hr.mono (inter_subset_left (t := S i))
  have hP := (hp i).mono (inter_subset_right (s := U ∪ V))
  rw [union_inter_distrib_right] at hV hP ⊢
  exact agree_union hl (hu.inter (ho i)) (hv.inter (ho i)) hV hP
    ((h₁.mono inter_subset_left).trans (hf.agrees i))
    ((h₂.mono inter_subset_left).trans (hg.agrees i))

theorem finite_glue (hl : Lower n O) (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (hp : ∀ i, Valid O (S i) (p i)) (he : ∀ i j, Agrees O (S i ∩ S j) (p i) (p j))
    (s : Finset ι) : ∃ f, Extends O S p (⋃ i ∈ s, S i) f := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_false,iUnion_empty]
    refine ⟨0,valid_zero,fun i z hz => ?_⟩
    rw [inside_empty ((mem_cycles.mp hz).1.mono inter_subset_left),map_zero,map_zero]
  | @insert i s _ ih =>
    obtain ⟨f,hf⟩ := ih
    rw [Finset.set_biUnion_insert]
    exact Extends.union hl ho hc hp (ho i) (isOpen_biUnion fun j _ => ho j)
      ⟨hp i,he i⟩ hf

theorem glue (hl : Lower n O) (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (hp : ∀ i, Valid O (S i) (p i)) (he : ∀ i j, Agrees O (S i ∩ S j) (p i) (p j)) :
    ∃ f, Valid O univ f ∧ ∀ i, Agrees O (S i) f (p i) := by
  let U (s : Finset ι) := ⋃ i ∈ s, S i
  have hu (s) : IsOpen (U s) := isOpen_biUnion fun j _ => ho j
  have mon : Monotone U := fun _ _ h => iUnion₂_mono' fun i hi => ⟨i,h hi,Subset.rfl⟩
  choose w hw using finite_glue hl ho hc hp he
  have ws (s : Finset ι) : Extends O S p (U s) (w s) := hw s
  have fin {k : ℕ} (a : Chain k X) : ∃ s, Inside (U s) a := by
    obtain ⟨K,hK,_,ha⟩ := compact_support (a := a) (U := univ) (fun _ _ => subset_univ _)
    obtain ⟨s,hs⟩ := hK.elim_finite_subcover S ho (fun x _ => mem_iUnion.mpr (hc x))
    exact ⟨s,ha.mono hs⟩
  let Z := cycles n O (univ : Set X)
  let v (z : Z) := w (fin z.val).choose z.val
  have ev (z : Z) {s} (h : Inside (U s) z.val) : v z = w s z.val :=
    (ws _).overlap hl ho hc (hu _) (hu _) (ws s) z.val
      ⟨(fin z.val).choose_spec.inter h,z.property.2⟩
  have add (a b : Z) : v (a+b) = v a + v b := by
    obtain ⟨s,hs⟩ := fin a.val
    obtain ⟨t,ht⟩ := fin b.val
    have hx := hs.mono (mon (Finset.subset_union_left (s₂ := t)))
    have hy := ht.mono (mon (Finset.subset_union_right (s₁ := s)))
    rw [ev _ (hx.add hy),ev _ hx,ev _ hy]
    exact map_add _ _ _
  let l : Z →+ ℚ := ⟨⟨v,ev 0 (s := ∅) Inside.zero |>.trans (map_zero _)⟩,add⟩
  obtain ⟨f,hf⟩ := extend_rat Z.subtype l (fun z hz => by
    rw [show z = 0 from Subtype.ext hz,map_zero])
  have hv {z : Chain n X} (hz : z ∈ Z) {s} (h : Inside (U s) z) : f z = w s z :=
    (hf ⟨z,hz⟩).trans (ev _ h)
  refine ⟨f,?_,fun i z hz => ?_⟩
  · intro z hz
    have hc := bounds_cycles hz
    obtain ⟨_,b,hb,he⟩ := mem_bounds.mp hz
    obtain ⟨s,hs⟩ := fin z
    obtain ⟨t,ht⟩ := fin b
    have hx := hs.mono (mon (Finset.subset_union_left (s₂ := t)))
    have hy := ht.mono (mon (Finset.subset_union_right (s₁ := s)))
    change f z = 0
    rw [hv hc hx]
    exact (ws _).valid (mem_bounds.mpr ⟨hx,b,hy,he⟩)
  · obtain ⟨s,hs⟩ := fin z
    rw [hv (cycles_mono (subset_univ _) hz) hs]
    exact (ws s).agrees i _ ⟨hs.inter (mem_cycles.mp hz).1,hz.2⟩

end TwoLink.External.Diag
