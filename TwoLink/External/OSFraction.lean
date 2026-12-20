module

public import TwoLink.External.OSOre

/-!
# Ordered expansion of an Ore fraction

For a homomorphism π on U with ordered abelian image, expand D_U in
formal series with coefficients in D. Each coefficient includes its
section monomial. Equalities and operations are independent of the
chosen right denominator.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries Crossed

variable {p : ℕ} {G Q D : Type} [Group G] [CommGroup Q] [LinearOrder Q]
  [MulLeftMono Q] [MulRightMono Q] [DivisionRing D] {U : Subgroup G}
  {r : Realization p G D} {π : U →* Q}

def polynomial (D Q : Type) [DivisionRing D] [Group Q] [LinearOrder Q]
    [MulLeftMono Q] [MulRightMono Q] : MonoidAlgebra D Q →+* Series Q D where
  toFun x := ⟨x.coeff, (x.coeff.support.finite_toSet.subset
    (fun _ h => Finsupp.mem_support_iff.mpr h)).isPWO⟩
  map_zero' := rfl
  map_one' := by
    apply Subtype.ext
    funext q
    change (Finsupp.single 1 (1 : D) : Q →₀ D) q = (mon 1 (1 : D)).val q
    rw [Finsupp.single_apply,coeff_mon]
  map_add' _ _ := rfl
  map_mul' x y := by
    apply Subtype.ext
    funext q
    change (x*y).coeff q = ∑ᶠ u, x.coeff u * y.coeff (u⁻¹*q)
    rw [MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
    symm
    apply finsum_eq_sum_of_support_subset
    exact fun _ h => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h)

def seriesMap (r : Realization p G D) (π : U →* Q) : crossed r π →+* Series Q D :=
  (polynomial D Q).comp (crossed r π).subtype

lemma series_ne {x : crossed r π} (hx : x ≠ 0) : seriesMap r π x ≠ 0 :=
  fun e => hx (Crossed.ext fun q => congrFun (congrArg Subtype.val e) q)

lemma series_single (q : Q) (d : D) (h : Piece r π q d) :
    seriesMap r π (single q d h) = mon q d := by
  apply Subtype.ext
  funext w
  change coeff (single q d h) w = _
  rw [coeff_single,coeff_mon]
  split <;> simp_all

/-- A denominator witnessing the expansion. -/
def Fraction (r : Realization p G D) (π : U →* Q) (d : D) (s : Series Q D) : Prop :=
  ∃ x y : crossed r π, y ≠ 0 ∧ d * eval r π y = eval r π x ∧
    s * seriesMap r π y = seriesMap r π x

namespace Fraction

variable {d e : D} {s t : Series Q D}

lemma exists_of_mem (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) :
    ∃ s, Fraction r π d s := by
  obtain ⟨x,y,hy,he⟩ := clear hl π hd
  exact ⟨seriesMap r π x * (seriesMap r π y)⁻¹,x,y,hy,he,inv_mul_cancel_right₀ (series_ne hy) _⟩

lemma of_crossed (x : crossed r π) : Fraction r π (eval r π x) (seriesMap r π x) :=
  ⟨x,1,one_ne_zero,by rw [map_one,mul_one],by rw [map_one,mul_one]⟩

lemma extend (hl : r.Linnell) (h : Fraction r π d s) (x y : crossed r π)
    (he : d * eval r π y = eval r π x) :
    s * seriesMap r π y = seriesMap r π x := by
  obtain ⟨a,b,hb,hd,hs⟩ := h
  obtain ⟨u,v,hu,hv⟩ := ore hl y b hb
  have hx : x*u = a*v := by
    apply eval_injective hl
    rw [map_mul,← he,mul_assoc,← map_mul,hv,map_mul,← mul_assoc,hd,map_mul]
  apply mul_right_cancel₀ (series_ne hu)
  rw [mul_assoc,← map_mul,hv,map_mul,← mul_assoc,hs,← map_mul,← hx,map_mul]

lemma unique (hl : r.Linnell) (h : Fraction r π d s) (k : Fraction r π d t) : s = t := by
  obtain ⟨x,y,hy,he,hv⟩ := k
  exact mul_right_cancel₀ (series_ne hy) ((h.extend hl _ _ he).trans hv.symm)

lemma add (hl : r.Linnell) (h : Fraction r π d s) (k : Fraction r π e t) :
    Fraction r π (d+e) (s+t) := by
  obtain ⟨x,y,hy,he,hs⟩ := h
  obtain ⟨a,b,hb,hk,ht⟩ := k
  obtain ⟨u,v,hu,huv⟩ := ore hl y b hb
  have nz : y*u ≠ 0 := fun h => mul_ne_zero (eval_ne hl hy) (eval_ne hl hu)
    (by rw [← map_mul,h,map_zero])
  refine ⟨x*u+a*v,y*u,nz,?_,?_⟩
  · rw [add_mul,huv,show e * eval r π (b*v) = eval r π (a*v) by rw [map_mul,← mul_assoc,hk,map_mul],
      ← huv,map_mul,← mul_assoc,he,map_add,map_mul,map_mul]
  · rw [add_mul,huv,show t * seriesMap r π (b*v) = seriesMap r π (a*v) by
      rw [map_mul,← mul_assoc,ht,map_mul],← huv,map_mul,← mul_assoc,hs,map_add,map_mul,map_mul]

lemma mul (hl : r.Linnell) (h : Fraction r π d s) (k : Fraction r π e t) :
    Fraction r π (d*e) (s*t) := by
  obtain ⟨x,y,hy,he,hs⟩ := h
  obtain ⟨a,b,hb,hk,ht⟩ := k
  obtain ⟨u,v,hu,huv⟩ := ore hl a y hy
  have nz : b*u ≠ 0 := fun h => mul_ne_zero (eval_ne hl hb) (eval_ne hl hu)
    (by rw [← map_mul,h,map_zero])
  refine ⟨x*v,b*u,nz,?_,?_⟩
  · rw [map_mul,mul_assoc,← mul_assoc e,hk,← map_mul,huv,map_mul,← mul_assoc,he,map_mul]
  · rw [map_mul,mul_assoc,← mul_assoc t,ht,← map_mul,huv,map_mul,← mul_assoc,hs,map_mul]

end Fraction


/-- The function is defined on D for convenience. Every algebraic law
below explicitly restricts its arguments to the appropriate closure. -/
def expand (r : Realization p G D) (π : U →* Q) (d : D) : Series Q D :=
  if h : ∃ s, Fraction r π d s then h.choose else 0

variable {d e : D}

lemma has_fraction (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) :
    Fraction r π d (expand r π d) := by
  have h := Fraction.exists_of_mem hl π hd
  rw [expand,dite_eq_left h]
  exact h.choose_spec

lemma expansion_eq (hl : r.Linnell) (π : U →* Q) (x : crossed r π) :
    expand r π (eval r π x) = seriesMap r π x :=
  (has_fraction hl π (member x)).unique hl (Fraction.of_crossed x)

lemma expand_piece (hl : r.Linnell) {q : Q} (hd : Piece r π q d) :
    expand r π d = mon q d := by
  have eq := expansion_eq hl π (single _ _ hd)
  rw [eval_single,series_single] at eq
  exact eq

lemma expand_zero (hl : r.Linnell) (π : U →* Q) : expand r π 0 = 0 := by
  simpa only [map_zero] using expansion_eq hl π 0

lemma expand_one (hl : r.Linnell) (π : U →* Q) : expand r π 1 = 1 := by
  simpa only [map_one] using expansion_eq hl π 1

lemma expand_add (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U)
    (he : e ∈ r.divClosure U) : expand r π (d+e) = expand r π d + expand r π e :=
  (has_fraction hl π (Subfield.add_mem _ hd he)).unique hl
    ((has_fraction hl π hd).add hl (has_fraction hl π he))

lemma expand_mul (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U)
    (he : e ∈ r.divClosure U) : expand r π (d*e) = expand r π d * expand r π e :=
  (has_fraction hl π (Subfield.mul_mem _ hd he)).unique hl
    ((has_fraction hl π hd).mul hl (has_fraction hl π he))

lemma expand_neg (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) :
    expand r π (-d) = -expand r π d :=
  eq_neg_of_add_eq_zero_left (by
    rw [← expand_add hl _ (Subfield.neg_mem _ hd) hd,neg_add_cancel,expand_zero hl])

lemma expand_inv (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U) :
    expand r π d⁻¹ = (expand r π d)⁻¹ := by
  by_cases hz : d = 0
  · rw [hz,inv_zero,expand_zero hl,inv_zero]
  exact (inv_eq_of_mul_eq_one_right (by
    rw [← expand_mul hl _ hd (Subfield.inv_mem _ hd),mul_inv_cancel₀ hz,expand_one hl])).symm

lemma expand_ne (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U)
    (hne : d ≠ 0) : expand r π d ≠ 0 := by
  intro he
  have h := expand_mul hl π hd (Subfield.inv_mem _ hd)
  rw [mul_inv_cancel₀ hne,expand_one hl,he,zero_mul] at h
  exact one_ne_zero h

lemma expand_sum (hl : r.Linnell) (π : U →* Q) {I : Type} (S : Finset I) (f : I → D)
    (h : ∀ i ∈ S, f i ∈ r.divClosure U) :
    expand r π (∑ i ∈ S, f i) = ∑ i ∈ S, expand r π (f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,expand_zero hl]
  | insert a S ha ih =>
    have hS : ∀ i ∈ S, f i ∈ r.divClosure U := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,expand_add hl _
      (h a (Finset.mem_insert_self _ _)) (Subfield.sum_mem _ hS),ih hS]

omit [CommGroup Q] [MulLeftMono Q] [MulRightMono Q] in
lemma sum_value {I : Type} (S : Finset I) (f : I → Series Q D) (q : Q) :
    (∑ i ∈ S, f i).val q = ∑ i ∈ S, (f i).val q := by
  change (space Q D).subtype (∑ i ∈ S, f i) q = _
  rw [map_sum,Finset.sum_apply]
  rfl

lemma clear_expansion (hl : r.Linnell) (π : U →* Q) (hd : d ∈ r.divClosure U)
    (x y : crossed r π) (he : d * eval r π y = eval r π x) (q : Q) :
    (∑ v ∈ (coeff y).support, (expand r π d).val (q*v⁻¹) * coeff y v) = coeff x q := by
  have hh := congrArg (fun z : Series Q D => z.val q) ((has_fraction hl π hd).extend hl _ _ he)
  rw [OrderedSeries.coeff_mul'] at hh
  rw [finsum_eq_sum_of_support_subset _ (s := (coeff y).support)] at hh
  · exact hh
  · exact fun _ h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)

end TwoLink.Algebra.Published.OS
