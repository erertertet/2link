module

public import TwoLink.External.SingularCompare
public import TwoLink.External.SingularAffine

/-!
# Coning straight chains

A cone over a positive-dimensional straight cycle has the prescribed
boundary. In degree zero the augmentation has to vanish as well.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n k : ℕ}

def On (P : Simplex n X → Prop) (c : Chain n X) : Prop := ∀ σ ∈ c.support, P σ

namespace On

variable {P : Simplex n X → Prop} {c b : Chain n X}

lemma single_of {σ : Simplex n X} (h : P σ) : On P (single σ) := by
  intro τ ht
  have he : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  exact he.symm ▸ h

lemma add (hc : On P c) (hb : On P b) : On P (c+b) :=
  fun σ h => (Finset.mem_union.mp (Finsupp.support_add h)).elim (hc σ) (hb σ)

lemma sub (hc : On P c) (hb : On P b) : On P (c-b) :=
  fun σ h => (Finset.mem_union.mp (Finsupp.support_sub h)).elim (hc σ) (hb σ)

lemma smul (hc : On P c) (z : ℤ) : On P (z • c) :=
  fun σ h => hc σ (Finsupp.support_smul h)

lemma zero : On P 0 := by simp [On]

lemma sum {I : Type} {f : I → Chain n X} {s : Finset I} (h : ∀ i ∈ s, On P (f i)) :
    On P (∑ i ∈ s, f i) := by
  intro σ hσ
  obtain ⟨i,hi,hiσ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hσ)
  exact h _ hi _ hiσ

lemma map (f : Chain n X →+ Chain k Y) {R : Simplex k Y → Prop}
    (h : ∀ σ ∈ c.support, On R (f (single σ))) : On R (f c) := by
  conv_rhs => rw [chain_sum c,map_sum]
  apply sum
  intro σ hσ
  rw [map_zsmul]
  exact (h _ hσ).smul _

lemma push_of (f : C(X,Y)) {R : Simplex n Y → Prop} (h : ∀ σ ∈ c.support, R (f.comp σ)) :
    On R (push n f c) := by
  apply map
  intro σ hσ
  rw [push_single]
  exact single_of (h _ hσ)

end On

lemma ext_on {A : Type} [AddCommGroup A] {f g : Chain n X →+ A} (c : Chain n X)
    (h : ∀ σ ∈ c.support, f (single σ) = g (single σ)) : f c = g c := by
  rw [chain_sum c,map_sum,map_sum]
  refine Finset.sum_congr rfl fun σ hs => ?_
  rw [map_zsmul,map_zsmul,h _ hs]

lemma straight_push {f : Simplex m (Delta k)} (hf : Straight f) {c : Chain n (Delta m)}
    (hc : On Straight c) : On Straight (push n f c) :=
  On.push_of _ fun _ h => hf.comp (hc _ h)

lemma straight_d {c : Chain (n+1) (Delta m)} (hc : On Straight c) : On Straight (d n c) := by
  apply On.map
  intro σ hσ
  rw [d_single]
  exact On.sum fun i _ => (On.single_of ((hc _ hσ).comp (straight_incl i))).smul _

def cone (n : ℕ) (a : Delta m) : Chain n (Delta m) →+ Chain (n+1) (Delta m) :=
  lift fun σ => single (join a σ)

@[simp] lemma cone_single (a : Delta m) (σ : Simplex n (Delta m)) :
    cone n a (single σ) = single (join a σ) := lift_single _ _

lemma straight_cone (a : Delta m) (c : Chain n (Delta m)) : On Straight (cone n a c) := by
  apply On.map
  intro σ _
  rw [cone_single]
  exact On.single_of (straight_join _ _)

lemma d_cone_single (a : Delta m) {σ : Simplex (n+1) (Delta m)} (h : Straight σ) :
    d (n+1) (cone (n+1) a (single σ)) = single σ - cone n a (d n (single σ)) := by
  rw [cone_single,d_single,Fin.sum_univ_succ,d_single,map_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib,join_face_zero _ h]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    join_face_succ,map_zsmul,cone_single]

lemma d_cone (a : Delta m) {c : Chain (n+1) (Delta m)} (h : On Straight c) :
    d (n+1) (cone (n+1) a c) = c - cone n a (d n c) :=
  ext_on (f := (d _).comp (cone _ a))
    (g := AddMonoidHom.id _ - (cone _ a).comp (d _)) c (fun _ e => d_cone_single _ (h _ e))

def augmentation (X : Type) [TopologicalSpace X] : Chain 0 X →+ ℤ :=
  lift fun _ => 1

@[simp] lemma augmentation_single (σ : Simplex 0 X) : augmentation X (single σ) = 1 :=
  lift_single _ _

lemma augmentation_d (c : Chain 1 X) : augmentation X (d 0 c) = 0 := by
  have h : (augmentation X).comp (d 0) = 0 := by
    apply chain_ext
    intro σ
    simp [d_edge]
  exact DFunLike.congr_fun h c

lemma d_cone_zero (a : Delta m) {c : Chain 0 (Delta m)} (h : On Straight c) :
    d 0 (cone 0 a c) = c - augmentation _ c • single (ContinuousMap.const _ a) := by
  have e (σ : Simplex 0 (Delta m)) (hs : σ ∈ c.support) :
      d 0 (cone 0 a (single σ)) = single σ - single (ContinuousMap.const _ a) := by
    rw [cone_single,d_edge,join_face_zero _ (h _ hs),join_edge_last]
  refine ext_on (f := (d 0).comp (cone 0 a)) (g := AddMonoidHom.id _ -
    (zmultiplesHom _ (single (ContinuousMap.const _ a))).comp (augmentation _)) c ?_
  intro σ hs
  simp only [AddMonoidHom.comp_apply,e _ hs,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    augmentation_single,zmultiplesHom_apply,one_smul]

end TwoLink.Singular
