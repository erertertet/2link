module

public import TwoLink.External.UniversalSeries
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Coset gradings in a Linnell realization

Elements of the homogeneous part over q are elements of D already multiplied
by their representative. Consequently the crossed product is a subring of
an ordinary monoid algebra, with no explicit cocycle in the multiplication.
Linnell independence gives injectivity of evaluation at 1 on this subring.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function

variable {p : ℕ} {G Q D : Type} [Group G] [Group Q] [DivisionRing D]
  {U V : Subgroup G} {r : Realization p G D} {π : U →* Q}

lemma rho_ne (r : Realization p G D) (g : G) : r.ρ g ≠ 0 :=
  ((Group.isUnit g).map r.ρ).ne_zero

lemma rho_mem (r : Realization p G D) {g : G} (h : g ∈ U) : r.ρ g ∈ r.divClosure U :=
  Subfield.subset_closure (Or.inr ⟨g,h,rfl⟩)

lemma scalar_mem (r : Realization p G D) (U : Subgroup G) (c : ZMod p) :
    r.k c ∈ r.divClosure U := Subfield.subset_closure (Or.inl ⟨c,rfl⟩)

lemma div_mono (r : Realization p G D) (h : U ≤ V) : r.divClosure U ≤ r.divClosure V :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

/-- Conjugation transports the entire division closure. -/
lemma conjugate {g : G} (h : ∀ x ∈ U, g*x*g⁻¹ ∈ V) {a : D} (ha : a ∈ r.divClosure U) :
    r.ρ g * a * r.ρ g⁻¹ ∈ r.divClosure V := by
  let c : D →+* D :=
    { toFun := fun x => r.ρ g * x * r.ρ g⁻¹
      map_one' := by rw [mul_one,← map_mul,mul_inv_cancel,map_one]
      map_zero' := by simp
      map_add' := fun x y => by simp only [mul_add,add_mul]
      map_mul' := fun x y => by
        simp only [mul_assoc]
        rw [← mul_assoc (r.ρ g⁻¹) (r.ρ g),← map_mul,inv_mul_cancel,map_one,one_mul] }
  have le : r.divClosure U ≤ (r.divClosure V).comap c := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨d,rfl⟩|⟨x,hx,rfl⟩)
    · change r.ρ g * r.k d * r.ρ g⁻¹ ∈ r.divClosure V
      rw [← (r.commute d g).eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      exact scalar_mem _ _ _
    · change r.ρ g * r.ρ x * r.ρ g⁻¹ ∈ r.divClosure V
      rw [← map_mul,← map_mul]
      exact rho_mem _ (h x hx)
  exact le ha

def kernel (π : U →* Q) : Subgroup G := π.ker.map U.subtype

lemma kernel_le (π : U →* Q) : kernel π ≤ U := by
  rintro _ ⟨g,_,rfl⟩
  exact g.property

lemma mem_kernel (π : U →* Q) (g : U) : (g : G) ∈ kernel π ↔ π g = 1 :=
  Subgroup.mem_map_iff_mem U.subtype_injective

lemma ker_conjugate (g : U) {a : D} (ha : a ∈ r.divClosure (kernel π)) :
    r.ρ g * a * r.ρ (g : G)⁻¹ ∈ r.divClosure (kernel π) := by
  apply conjugate _ ha
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨g*x*g⁻¹,(inferInstance : π.ker.Normal).conj_mem x hx g,rfl⟩

def Piece (r : Realization p G D) (π : U →* Q) (q : Q) (a : D) : Prop :=
  a = 0 ∨ ∃ g : U, π g = q ∧ a * r.ρ (g : G)⁻¹ ∈ r.divClosure (kernel π)

namespace Piece

variable {q w : Q} {a b : D}

lemma zero (r : Realization p G D) (π : U →* Q) (q : Q) : Piece r π q 0 := Or.inl rfl

lemma atom (r : Realization p G D) (π : U →* Q) (g : U) : Piece r π (π g) (r.ρ g) :=
  Or.inr ⟨g,rfl,by rw [← map_mul,mul_inv_cancel,map_one]; exact Subfield.one_mem _⟩

lemma iff_at (g : U) (hg : π g = q) :
    Piece r π q a ↔ a * r.ρ (g : G)⁻¹ ∈ r.divClosure (kernel π) := by
  refine ⟨?_,fun h => Or.inr ⟨g,hg,h⟩⟩
  rintro (rfl|⟨v,hv,ha⟩)
  · rw [zero_mul]
    exact Subfield.zero_mem _
  have hk : (↑(v*g⁻¹) : G) ∈ kernel π := (mem_kernel _ _).mpr (by rw [map_mul,map_inv,hv,hg,mul_inv_cancel])
  have hh := (r.divClosure (kernel π)).mul_mem ha (rho_mem r hk)
  rw [mul_assoc,← map_mul,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_left] at hh
  exact hh

lemma one_iff : Piece r π 1 a ↔ a ∈ r.divClosure (kernel π) := by
  rw [iff_at (1 : U) (map_one π)]
  simp

lemma inside (ha : Piece r π q a) : a ∈ r.divClosure U := by
  rcases ha with rfl|⟨g,_,h⟩
  · exact Subfield.zero_mem _
  have k := (r.divClosure U).mul_mem (div_mono r (kernel_le _) h) (rho_mem r g.property)
  rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at k
  exact k

lemma nonzero (ha : Piece r π q a) (hn : a ≠ 0) : ∃ g : U, π g = q :=
  let ⟨g,hg,_⟩ := ha.resolve_left hn
  ⟨g,hg⟩

lemma add (ha : Piece r π q a) (hb : Piece r π q b) : Piece r π q (a+b) := by
  by_cases hn : a = 0
  · rwa [hn,zero_add]
  obtain ⟨g,hg⟩ := ha.nonzero hn
  rw [iff_at g hg,add_mul]
  exact Subfield.add_mem _ ((iff_at g hg).mp ha) ((iff_at g hg).mp hb)

lemma neg (ha : Piece r π q a) : Piece r π q (-a) := by
  rcases ha with rfl|⟨g,hg,h⟩
  · exact Or.inl neg_zero
  rw [iff_at g hg,neg_mul]
  exact Subfield.neg_mem _ h

lemma mul (ha : Piece r π q a) (hb : Piece r π w b) : Piece r π (q*w) (a*b) := by
  rcases ha with rfl|⟨g,hg,h⟩
  · exact Or.inl (zero_mul _)
  rcases hb with rfl|⟨v,hv,k⟩
  · exact Or.inl (mul_zero _)
  subst q w
  rw [iff_at (g*v) (map_mul π _ _),Subgroup.coe_mul,mul_inv_rev,map_mul]
  have hm := (r.divClosure (kernel π)).mul_mem h (ker_conjugate g k)
  simp only [mul_assoc] at hm ⊢
  rw [← mul_assoc (r.ρ (g : G)⁻¹) (r.ρ g),← map_mul,inv_mul_cancel,map_one,one_mul] at hm
  exact hm

lemma inv (ha : Piece r π q a) : Piece r π q⁻¹ a⁻¹ := by
  rcases ha with rfl|⟨g,hg,h⟩
  · exact Or.inl inv_zero
  subst q
  rw [iff_at g⁻¹ (map_inv π g),Subgroup.coe_inv,inv_inv]
  have hm := ker_conjugate g⁻¹ ((r.divClosure (kernel π)).inv_mem h)
  rw [Subgroup.coe_inv,inv_inv,mul_inv_rev,← map_inv,inv_inv,← mul_assoc,← map_mul,
    inv_mul_cancel,map_one,one_mul] at hm
  exact hm

end Piece

def fiber (r : Realization p G D) (π : U →* Q) (q : Q) : AddSubgroup D where
  carrier := {a | Piece r π q a}
  zero_mem' := Piece.zero _ _ _
  add_mem' ha hb := Piece.add ha hb
  neg_mem' ha := Piece.neg ha

def crossed (r : Realization p G D) (π : U →* Q) : Subring (MonoidAlgebra D Q) where
  carrier := {v | ∀ q, Piece r π q (v.coeff q)}
  zero_mem' := fun _ => Piece.zero _ _ _
  one_mem' := by
    intro q
    change Piece r π q ((MonoidAlgebra.single 1 (1 : D)).coeff q)
    by_cases h : q = 1
    · subst q
      simpa only [MonoidAlgebra.coeff_single,Finsupp.single_eq_same,Piece.one_iff] using
        (Subfield.one_mem (r.divClosure (kernel π)))
    rw [MonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne h]
    exact Piece.zero _ _ _
  add_mem' ha hb q := Piece.add (ha q) (hb q)
  neg_mem' ha q := Piece.neg (ha q)
  mul_mem' {x y} hx hy q := by
    rw [MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
    apply (fiber r π q).sum_mem
    intro v _
    have hm := (hx v).mul (hy (v⁻¹*q))
    rw [mul_inv_cancel_left] at hm
    exact hm


namespace Crossed

def total (D Q : Type) [DivisionRing D] [Group Q] : MonoidAlgebra D Q →+* D :=
  MonoidAlgebra.liftNCRingHom (RingHom.id _) 1 (fun _ _ => Commute.one_right _)

@[simp] lemma total_single (q : Q) (d : D) : total D Q (MonoidAlgebra.single q d) = d := by
  simp [total,MonoidAlgebra.liftNCRingHom_single]

lemma total_sum (x : MonoidAlgebra D Q) :
    total D Q x = ∑ q ∈ x.coeff.support, x.coeff q := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x,Finsupp.sum,map_sum]
  simp

def eval (r : Realization p G D) (π : U →* Q) : crossed r π →+* D :=
  (total D Q).comp (crossed r π).subtype

def coeff (v : crossed r π) : Q →₀ D := v.val.coeff

lemma piece (v : crossed r π) (q : Q) : Piece r π q (coeff v q) := v.property q

@[ext] lemma ext {x y : crossed r π} (h : ∀ q, coeff x q = coeff y q) : x = y :=
  Subtype.ext (MonoidAlgebra.ext (Finsupp.ext h))

lemma eval_sum (x : crossed r π) :
    eval r π x = ∑ q ∈ (coeff x).support, coeff x q := total_sum _

def single (q : Q) (x : D) (h : Piece r π q x) : crossed r π :=
  ⟨MonoidAlgebra.single q x,by
    intro w
    rw [MonoidAlgebra.coeff_single,Finsupp.single_apply]
    split
    · rename_i e
      rwa [e]
    exact Piece.zero _ _ _⟩

@[simp] lemma eval_single (q : Q) (x : D) (h : Piece r π q x) :
    eval r π (single q x h) = x := total_single _ _

@[simp] lemma coeff_single (q w : Q) (x : D) (h : Piece r π q x) :
    coeff (single q x h) w = if w = q then x else 0 := Finsupp.single_apply

lemma coeff_mul (x y : crossed r π) (q : Q) :
    coeff (x*y) q = ∑ v ∈ (coeff y).support, coeff x (q*v⁻¹) * coeff y v :=
  MonoidAlgebra.coeff_mul_apply_right _ _ _

lemma member (x : crossed r π) : eval r π x ∈ r.divClosure U := by
  rw [eval_sum]
  exact Subfield.sum_mem _ fun q _ => (piece x q).inside

/-- Distinct nonzero homogeneous components are independent over
the division closure of the kernel. -/
theorem eval_injective (hl : r.Linnell) : Injective (eval r π) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let S := (coeff x).support
  let e := (Fintype.equivFin S).symm
  choose g hg using fun q : S =>
    (piece x q.val).nonzero (Finsupp.mem_support_iff.mp q.property)
  let a (q : S) := coeff x q.val * r.ρ (g q : G)⁻¹
  have ha (q : S) : a q ∈ r.divClosure (kernel π) :=
    (Piece.iff_at _ (hg q)).mp (piece x q.val)
  have mul (q : S) : a q * r.ρ (g q) = coeff x q.val := by
    unfold a
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  have zero : ∀ q : S, a q = 0 := by
    have ind (i j : Fin (Fintype.card S)) (h : (g (e i) : G) * (g (e j) : G)⁻¹ ∈ kernel π) :
        i = j := by
      have hh := (mem_kernel π (g (e i) * (g (e j))⁻¹)).mp h
      rw [map_mul,map_inv,hg,hg,mul_inv_eq_one] at hh
      exact e.injective (Subtype.ext hh)
    have eq : (∑ q : S, a q * r.ρ (g q)) = 0 := by
      simp only [mul]
      rw [eval_sum] at hx
      exact (Finset.sum_attach S (coeff x)).trans hx
    have hz := hl.independent (kernel π) _ (fun i => (g (e i) : G)) (fun i => a (e i))
      ind (fun i => ha _) ((e.sum_comp (fun q => a q * r.ρ (g q))).trans eq)
    intro q
    obtain ⟨i,rfl⟩ := e.surjective q
    exact hz i
  ext q
  change coeff x q = 0
  by_contra h
  let i : S := ⟨q,Finsupp.mem_support_iff.mpr h⟩
  exact h ((mul i).symm.trans (by rw [zero,zero_mul]))

end Crossed
end TwoLink.Algebra.Published.OS
