module

public import TwoLink.External.ThomOverlap

/-!
# Relative descent for singular two-cocycles

Normalized potentials on overlaps satisfy the triple-overlap identity
by uniqueness. Correct the local primitives by these potentials. The
resulting edge labels agree on the overlap of any two charts, so they
can be evaluated on any small representative of a homology class.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular Set

variable {Y A : Type} [TopologicalSpace Y] [AddCommGroup A] {O : Set Y}
    {c : Chain 2 Y →+ A}

def At (c : Chain 2 Y →+ A) (O : Set Y) (x : Y) : Prop :=
  ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ Relative c O U

theorem at_outside (h : IsOpen O) (hc : Vanish c O) {x : Y} (hx : x ∈ O) :
    At c O x := by
  refine ⟨O,h,hx,0,?_,fun _ _ => rfl⟩
  exact fun σ hσ => by simp [hc σ hσ,δ]

theorem open_at : IsOpen {x : Y | At c O x} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨U,ho,hx,h⟩
  exact ⟨U,fun y hy => ⟨U,ho,hy,h⟩,ho,hx⟩

theorem glue (h : Regular O) (H : ∀ x, At c O x) :
    ∃ (U : Y → Set Y) (b : Simplex 1 Y → A), (∀ i, IsOpen (U i)) ∧
      (∀ i, i ∈ U i) ∧ ∀ i, Primitive c (U i) b := by
  classical
  choose U ho hx p hp zp using H
  have hN (i j : Y) : ∃ r, ExactOn (p i - p j) (U i ∩ U j) r ∧
      ∀ y ∈ (U i ∩ U j) ∩ O, r y = 0 := by
    apply ((hp i).sub (hp j)).normalized h _ ((ho i).inter (ho j))
    intro e he
    rw [Pi.sub_apply,zp i e (he.trans (inter_subset_inter inter_subset_left Subset.rfl)),
      zp j e (he.trans (inter_subset_inter inter_subset_right Subset.rfl)),sub_zero]
  choose r hr zr using hN
  have he (i j k x : Y) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      r i k x - r j k x = r i j x := by
    apply normalized_unique (s := r i k - r j k) h (((ho i).inter (ho j)).inter (ho k))
      _ _ (show x ∈ _ from ⟨⟨hi,hj⟩,hk⟩)
    · intro e hs
      have hi' := (hs.trans inter_subset_left).trans inter_subset_left
      have hj' := (hs.trans inter_subset_left).trans inter_subset_right
      have hk' := hs.trans inter_subset_right
      rw [show diff (r i k - r j k) e = diff (r i k) e - diff (r j k) e by
        simp only [diff,Pi.sub_apply]; abel,
        ← hr i k e (subset_inter hi' hk'),← hr j k e (subset_inter hj' hk'),
        ← hr i j e (hs.trans inter_subset_left)]
      simp only [Pi.sub_apply]
      abel
    · rintro y ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
      rw [Pi.sub_apply,zr i k _ ⟨⟨h₁,h₃⟩,h₄⟩,zr j k _ ⟨⟨h₂,h₃⟩,h₄⟩,
        zr i j _ ⟨⟨h₁,h₂⟩,h₄⟩,sub_zero]
  let a (i x : Y) := r i x x
  let q (i : Y) := p i - diff (a i)
  have agree (i j : Y) (e : Simplex 1 Y) (hi : range e ⊆ U i) (hj : range e ⊆ U j) :
      q i e = q j e := by
    have eq := hr i j e (subset_inter hi hj)
    rw [Pi.sub_apply,diff,
      ← he i j _ _ (hi (mem_range_self (.single 1))) (hj (mem_range_self _)) (hx _),
      ← he i j _ _ (hi (mem_range_self (.single 0))) (hj (mem_range_self _)) (hx _)] at eq
    simp only [q,Pi.sub_apply,diff,a]
    rw [← sub_eq_zero]
    convert sub_eq_zero.mpr eq using 1
    abel
  let b (e : Simplex 1 Y) :=
    if he : ∃ i, range e ⊆ U i then q he.choose e else 0
  have hb (i : Y) (e : Simplex 1 Y) (hi : range e ⊆ U i) : b e = q i e := by
    have he : ∃ j, range e ⊆ U j := ⟨i,hi⟩
    rw [show b e = q he.choose e from dite_eq_left he]
    exact agree _ _ _ he.choose_spec hi
  refine ⟨U,b,ho,hx,fun i σ hσ => ?_⟩
  rw [(hp i).change (a i) σ hσ,δ,δ,hb i _ ((face_range σ _).trans hσ),
    hb i _ ((face_range σ _).trans hσ),hb i _ ((face_range σ _).trans hσ)]

theorem zero_of_local (h : Regular O) (hc : Closed c) (H : ∀ x, At c O x)
    (z : Cycles 1 Y) : c z.val = 0 := by
  obtain ⟨U,b,ho,hx,hb⟩ := glue h H
  obtain ⟨w,hw,he⟩ := small_representative ho (fun x => ⟨x,hx x⟩) (classOf 1 z)
  have hs : c w.val = ((lift b).comp (d 1)) w.val := by
    apply ext_on
    intro σ hσ
    obtain ⟨i,hi⟩ := hw σ hσ
    rw [hb i σ hi,δ_eq,AddMonoidHom.comp_apply]
  rw [AddMonoidHom.comp_apply,cycle_d,map_zero] at hs
  obtain ⟨v,hv⟩ := (class_eq_iff _ _).mp he
  have hz := hc v
  rw [hv,map_sub,hs,zero_sub,neg_eq_zero] at hz
  exact hz

end TwoLink.External.Thom
