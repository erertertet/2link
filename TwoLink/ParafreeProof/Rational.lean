module

public import TwoLink.ParafreeProof.Tower
public import TwoLink.ParafreeProof.Perturb

/-!
# Rational derived subgroups and the two integral coordinates

Lift a mod-p character to arbitrarily large p-power targets. Every element
of finite order in the abelianization must map to zero mod p. This proves
the exact RFRS inclusion without invoking the structure theorem for
finitely generated abelian groups.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {p : ℕ} [Fact p.Prime] {G F I : Type} [Group G] [Group F]

theorem ProjectiveP.torsion (h : ProjectiveP p G) {g : G} {k : ℕ}
    (hk : k ≠ 0) (hg : g^k ∈ commutator G) (f : G →* ModChar p) : f g = 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt k hp.one_lt
  have he' : e ≠ 0 := by rintro rfl; simp at he; omega
  let d := dvd_pow_self p he'
  let q := (ZMod.castHom d (ZMod p)).toAddMonoidHom.toMultiplicative
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨a,ha⟩ := ZMod.castHom_surjective d v.toAdd
    exact ⟨.ofAdd a, Multiplicative.toAdd.injective ha⟩
  obtain ⟨b,hb⟩ := h _ _ (IsPGroup.of_card (card_modChar (p^e))) (pgroup_modChar p) q hq f
  have hbg : b (g^k) = 1 := Group.Abelianization.commutator_le_ker b hg
  let t := (b g).toAdd.val
  have ht : (t : ZMod (p^e)) = (b g).toAdd := ZMod.natCast_zmod_val _
  have hz : p^e ∣ k*t := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul,ht,← nsmul_eq_mul,← toAdd_pow,← map_pow,hbg,toAdd_one]
  have hd : p ∣ t := by
    by_contra hn
    have cp := (hp.coprime_iff_not_dvd.mpr hn).pow_left e
    exact (not_le.mpr he) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (cp.dvd_of_dvd_mul_right hz))
  rw [← hb,MonoidHom.comp_apply]
  apply Multiplicative.toAdd.injective
  change ZMod.castHom d (ZMod p) (b g).toAdd = 0
  rw [← ht,map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

namespace Frattini

def chain [Group.FG G] [IsFreeGroup F] {j : F →* G}
    (cmp : PComparison p j) (sep : ResiduallyP p G) : RFRS G where
  H := tower p G
  start := rfl
  normal := normal p G
  finite := finite p G
  down n := down p _
  separating := separating p sep
  rational n x _ hk hx := by
    obtain ⟨r,hr⟩ := index p G n
    exact (member p _ x).mpr ((cmp.cover_pow _ hr).projective.torsion hk hx)

/-- Every integral character takes values divisible by p^n at level n. -/
theorem divide (α : G →* Multiplicative ℤ) (n : ℕ) :
    ∃ β : tower p G n →* Multiplicative ℤ, ∀ g : tower p G n,
      Gradient.ht α g = (p:ℤ)^n * Gradient.ht β g := by
  induction n with
  | zero =>
    exact ⟨α.comp (tower p G 0).subtype,fun g => by rw [pow_zero,one_mul]; rfl⟩
  | succ n ih =>
    obtain ⟨β,hβ⟩ := ih
    let ι : tower p G (n+1) →* tower p G n := Subgroup.inclusion (down p _)
    let v (g : tower p G (n+1)) := Gradient.ht β (ι g)
    have dv (g) : (p:ℤ) ∣ v g := by
      have h := (member p _ (ι g)).mp g.property ((Int.castAddHom (ZMod p)).toMultiplicative.comp β)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Multiplicative.toAdd h)
    have hm (g h : tower p G (n+1)) :
        Multiplicative.ofAdd (v (g*h) / p) =
          Multiplicative.ofAdd (v g / p) * Multiplicative.ofAdd (v h / p) := by
      apply Multiplicative.toAdd.injective
      have he : v (g*h) = v g + v h := by unfold v; rw [map_mul,Gradient.ht_mul]
      exact he ▸ Int.add_ediv_of_dvd_left (dv g)
    let δ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (v g / p)) hm
    refine ⟨δ,fun g => ?_⟩
    change Gradient.ht α (ι g : tower p G n) = (p:ℤ)^(n+1) * (v g / p)
    rw [hβ,pow_succ,mul_assoc,Int.mul_ediv_cancel' (dv g)]

open Gradient

theorem normalize (α : G →* Multiplicative ℤ) (n : ℕ) :
    ∃ β : tower p G n →* Multiplicative ℤ, ∀ g : G,
      ht β ⟨g^(p^n),power p _ _⟩ = ht α g := by
  obtain ⟨β,hβ⟩ := divide (p := p) α n
  refine ⟨β,fun g => ?_⟩
  have he := hβ ⟨_,power p g n⟩
  change ht α (g^(p^n)) = _ at he
  conv_lhs at he => rw [← zpow_natCast,ht_pow,Nat.cast_pow]
  exact mul_left_cancel₀ (pow_ne_zero n (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    he.symm

theorem coordinates [Nontrivial I] {x : I → G} (hab : AbelianBasis x) (n : ℕ) :
    TwoCoordinates ((FreeGroup.lift x).subgroupComap (tower p G n)) := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let a (l : I) : Multiplicative ℤ := .ofAdd (if l = i then 1 else 0)
  obtain ⟨α,hα⟩ := (hab.eval (Multiplicative ℤ)).2 a
  obtain ⟨β,hβ⟩ := (hab.eval (Multiplicative ℤ)).2 (fun _ => Multiplicative.ofAdd 1)
  obtain ⟨A,hA⟩ := normalize (p := p) α n
  obtain ⟨B,hB⟩ := normalize (p := p) β n
  let f := FreeGroup.lift x
  have fe (l : I) : f ((FreeGroup.of l)^(p^n)) = (x l)^(p^n) := by
    rw [map_pow,FreeGroup.lift_apply_of]
  let v (l : I) : (tower p G n).comap f :=
    ⟨(FreeGroup.of l)^(p^n),by rw [Subgroup.mem_comap,fe]; exact power _ _ _⟩
  have ev (l : I) : f.subgroupComap (tower p G n) (v l) = ⟨_,power p (x l) n⟩ :=
    Subtype.ext (fe _)
  refine ⟨v i,v j,A,B,?_,?_,?_⟩
  · rw [ev,hA]
    exact (congrArg Multiplicative.toAdd (congrFun hα i)).trans (by simp [a])
  · rw [ev,hA]
    exact (congrArg Multiplicative.toAdd (congrFun hα j)).trans (by simp [a,hij.symm])
  · rw [ev,hB]
    exact congrArg Multiplicative.toAdd (congrFun hβ j)

end Frattini
end TwoLink.Algebra
