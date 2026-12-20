module

public import TwoLink.External.DiagSign

/-!
# Relative Thom class of the diagonal

On a simply connected topological five-manifold, orient all local
indices at once. Their rational extensions glue on the chart squares
and the complement of the diagonal. The resulting cochain takes the
integral chart index, up to sign, on each local relative cycle.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

lemma Valid.smul {O U : Set X} {f : Weight n X} (hf : Valid O U f) (s : ℤ) :
    Valid O U (s • f) := by
  intro z hz
  change (s • f) z = 0
  rw [AddMonoidHom.smul_apply,show f z = 0 from hf hz,smul_zero]

lemma off_agree {O U : Set X} {f g : Weight n X}
    (hf : Valid O U f) (hg : Valid O U g) (h : U ⊆ O) : Agrees O U f g := by
  intro z hz
  have ho := Inside.mono hz.1 h
  exact (hf.off hz.1 ho).trans (hg.off hz.1 ho).symm

namespace Chart

variable [T2Space X] [ChartedSpace Model X]

theorem Oriented.overlap {s : Chart X → ℤˣ} (hs : Oriented s) (b c : Chart X) :
    Agrees (off X) (b.sq ∩ c.sq) ((s b : ℤ) • b.weight) ((s c : ℤ) • c.weight) := by
  have low : Lower 5 (off X) := diagonal_vanish (n := 4) (by decide)
  have hb := (b.weight_valid.smul (s b : ℤ)).mono (inter_subset_left (t := c.sq))
  have hc := (c.weight_valid.smul (s c : ℤ)).mono (inter_subset_right (s := b.sq))
  apply agree_near low hb hc
  rintro ⟨x,y⟩ h
  have ho := b.square_open.inter c.square_open
  by_cases e : x = y
  · subst y
    obtain ⟨W,hW,hw⟩ := sign_spec h.1.1 h.2.1
    let V := (b.sq ∩ c.sq) ∩ (interior W ×ˢ interior W)
    have hv := mem_interior_iff_mem_nhds.mpr hW
    refine ⟨V,ho.inter (isOpen_interior.prod isOpen_interior),⟨h,hv,hv⟩,
      inter_subset_left,?_⟩
    intro z hz
    have hsub : V ⊆ W ×ˢ W :=
      inter_subset_right.trans (Set.prod_mono interior_subset interior_subset)
    rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,hw z (cycles_mono hsub hz),
      ← mul_smul,mul_comm,← Units.val_mul,hs b c x h.1.1 h.2.1]
  · exact ⟨_,ho.inter isClosed_diagonal.isOpen_compl,⟨h,e⟩,inter_subset_left,
      off_agree (hb.mono inter_subset_left) (hc.mono inter_subset_left) inter_subset_right⟩

end Chart

structure IsThom (f : Weight 5 (X × X)) : Prop where
  valid : Valid (off X) univ f
  local_index : ∀ c : Chart X, ∃ s : ℤˣ,
    ∀ z : cycles 5 (off X) c.sq, f z.val = (s : ℤ) • (c.number z : ℚ)

theorem thom [T2Space X] [ChartedSpace Model X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] : ∃ f : Weight 5 (X × X), IsThom f := by
  obtain ⟨s,hs⟩ := Chart.orient (X := X)
  let S : Option (Chart X) → Set (X × X)
    | none => off X
    | some c => c.sq
  let p : Option (Chart X) → Weight 5 (X × X)
    | none => 0
    | some c => (s c : ℤ) • c.weight
  have ho : ∀ i, IsOpen (S i)
    | none => isClosed_diagonal.isOpen_compl
    | some c => c.square_open
  have hc : ∀ x, ∃ i, x ∈ S i := by
    rintro ⟨x,y⟩
    by_cases e : x = y
    · subst y
      obtain ⟨c,hc⟩ := Chart.covers x
      exact ⟨some c,hc,hc⟩
    · exact ⟨none,e⟩
  have hp : ∀ i, Valid (off X) (S i) (p i)
    | none => valid_zero
    | some c => c.weight_valid.smul _
  have he : ∀ i j, Agrees (off X) (S i ∩ S j) (p i) (p j)
    | none,j => off_agree ((hp none).mono inter_subset_left)
        ((hp j).mono inter_subset_right) inter_subset_left
    | some c,none => off_agree ((hp (some c)).mono inter_subset_left)
        ((hp none).mono inter_subset_right) inter_subset_right
    | some b,some c => hs.overlap b c
  have low : Lower 5 (off X) := diagonal_vanish (n := 4) (by decide)
  obtain ⟨f,hf,hp'⟩ := glue low ho hc hp he
  refine ⟨f,hf,fun c => ⟨s c,fun z => ?_⟩⟩
  exact (hp' (some c) z.val z.property).trans
    (by change (s c : ℤ) • c.weight z.val = _; rw [Chart.weight_val])

namespace IsThom

variable {f : Weight 5 (X × X)} (hf : IsThom f)
include hf

theorem boundary (z : Chain 6 (X × X)) : f (d 5 z) = 0 :=
  hf.valid.boundary (fun _ _ => subset_univ _)

theorem away {z : Chain 5 (X × X)} (h : Inside (off X) z) : f z = 0 :=
  hf.valid.off (fun _ _ => subset_univ _) h

theorem zero_iff (c : Chart X) {z : Chain 5 (X × X)} (hz : z ∈ cycles 5 (off X) c.sq) :
    f z = 0 ↔ z ∈ bounds 5 (off X) c.sq := by
  obtain ⟨s,hs⟩ := hf.local_index c
  let v : cycles 5 (off X) c.sq := ⟨z,hz⟩
  change f v.val = 0 ↔ v.val ∈ _
  rw [hs v,← Chart.number_zero v]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

end IsThom
end TwoLink.External.Diag
