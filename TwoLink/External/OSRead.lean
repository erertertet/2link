module

public import TwoLink.External.OSPolynomial

/-!
# Reading the actual group coefficients

In a Linnell realization every finite group-ring element has unique
coefficients. In particular, a homogeneous term with finite residual
coefficient can only have support in the corresponding group fibre.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function

variable {p : ℕ} {G Q D : Type} [Group G] [DivisionRing D] [CommGroup Q]
  {r : Realization p G D} {U H V : Subgroup G} {a b : D} {g : G}

def read (r : Realization p G D) (a : D) (g : G) : ZMod p :=
  if h : ∃ x, groupMap r x = a then h.choose.coeff g else 0

variable [Fact p.Prime]

lemma read_map (hl : r.Linnell) (x : MonoidAlgebra (ZMod p) G) (g : G) :
    read r (groupMap r x) g = x.coeff g := by
  have e : ∃ y, groupMap r y = groupMap r x := ⟨x,rfl⟩
  rw [read,dite_eq_left e,group_injective hl e.choose_spec]

lemma read_zero (hl : r.Linnell) (g : G) : read r 0 g = 0 := by
  have h := read_map hl 0 g
  rw [map_zero] at h
  exact h

lemma read_one (hl : r.Linnell) (g : G) : read r 1 g = if g = 1 then 1 else 0 := by
  have h := read_map hl 1 g
  rw [map_one] at h
  rw [h]
  exact Finsupp.single_apply

lemma read_add (hl : r.Linnell) (ha : a ∈ finiteRing r U) (hb : b ∈ finiteRing r U)
    (g : G) : read r (a+b) g = read r a g + read r b g := by
  obtain ⟨x,_,rfl⟩ := lift_finite ha
  obtain ⟨y,_,rfl⟩ := lift_finite hb
  rw [← map_add,read_map hl,read_map hl,read_map hl]
  rfl

lemma read_sum (hl : r.Linnell) {I : Type} (S : Finset I) (f : I → D)
    (hf : ∀ i ∈ S, f i ∈ finiteRing r U) (g : G) :
    read r (∑ i ∈ S, f i) g = ∑ i ∈ S, read r (f i) g := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,read_zero hl]
  | @insert i S h ih =>
    have he := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert h,Finset.sum_insert h,read_add hl (hf _ (Finset.mem_insert_self _ _))
      (Subring.sum_mem _ he),ih he]

lemma read_shift (hl : r.Linnell) (ha : a ∈ finiteRing r U) (g : G) (c : ZMod p) (h : G) :
    read r (a * (r.k c * r.ρ g)) h = read r a (h*g⁻¹) * c := by
  obtain ⟨x,_,rfl⟩ := lift_finite ha
  rw [← group_single,← map_mul,read_map hl,read_map hl,
    MonoidAlgebra.coeff_mul_single_apply]

lemma read_mul (hl : r.Linnell) (ha : a ∈ finiteRing r U) (hb : b ∈ finiteRing r U)
    (h : read r (a*b) g ≠ 0) : ∃ u v : G, read r a u ≠ 0 ∧ read r b v ≠ 0 ∧ u*v = g := by
  obtain ⟨x,_,rfl⟩ := lift_finite ha
  obtain ⟨y,_,rfl⟩ := lift_finite hb
  rw [← map_mul,read_map hl,MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum] at h
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u,u⁻¹*g,?_,?_,mul_inv_cancel_left _ _⟩
  · rw [read_map hl]; exact left_ne_zero_of_mul hu
  rw [read_map hl]; exact right_ne_zero_of_mul hu

lemma read_support (hl : r.Linnell) (ha : a ∈ finiteRing r U) (h : read r a g ≠ 0) :
    g ∈ U := by
  obtain ⟨x,hx,rfl⟩ := lift_finite ha
  rw [read_map hl] at h
  exact hx _ (Finsupp.mem_support_iff.mpr h)

lemma read_finite (hl : r.Linnell) (ha : a ∈ finiteRing r U) :
    (support (read r a)).Finite := by
  obtain ⟨x,_,rfl⟩ := lift_finite ha
  exact x.coeff.support.finite_toSet.subset fun g h => Finsupp.mem_support_iff.mpr
    (by rw [← read_map hl]; exact h)

lemma read_nonzero (hl : r.Linnell) (ha : a ∈ finiteRing r U) (h : a ≠ 0) :
    ∃ g, read r a g ≠ 0 := by
  obtain ⟨x,_,rfl⟩ := lift_finite ha
  by_contra! he
  have hx : x = 0 := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    rw [← read_map hl]
    exact he g
  exact h (by rw [hx,map_zero])

omit [Fact p.Prime] in
lemma finite_mono (r : Realization p G D) (h : U ≤ H) : finiteRing r U ≤ finiteRing r H :=
  finite_le (finite_scalar _ _) fun _ hg => finite_rho _ (h hg)

variable {π : H →* Q} {q : Q} [V.Normal]

omit [Fact p.Prime] in
lemma finite_term (hk : kernel π = V) (ha : (ordinary r V).Tag π q a) :
    a ∈ finiteRing r H := by
  rcases ha with rfl|⟨g,_,h⟩
  · exact Subring.zero_mem _
  have sub : V ≤ H := hk.ge.trans (kernel_le π)
  have he := (finiteRing r H).mul_mem (finite_mono r sub h) (finite_rho r g.property)
  rwa [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at he

lemma read_term (hl : r.Linnell) (hk : kernel π = V) (ha : (ordinary r V).Tag π q a)
    (h : read r a g ≠ 0) : ∃ u : H, (u : G) = g ∧ π u = q := by
  let u : H := ⟨g,read_support hl (finite_term hk ha) h⟩
  refine ⟨u,rfl,?_⟩
  rcases ha with rfl|⟨v,hv,hm⟩
  · exact (h (read_zero hl g)).elim
  have hp := read_shift hl (show a * r.ρ (v : G)⁻¹ ∈ finiteRing r V from hm) v 1 g
  rw [map_one,one_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,mul_one] at hp
  have e := read_support hl (show a * r.ρ (v : G)⁻¹ ∈ finiteRing r V from hm)
    (show read r _ (g * (v : G)⁻¹) ≠ 0 by rw [← hp]; exact h)
  have eq := (mem_kernel π (u*v⁻¹)).mp (hk.ge e)
  rw [map_mul,map_inv,mul_inv_eq_one] at eq
  exact eq.trans hv

end TwoLink.Algebra.Published.OS
