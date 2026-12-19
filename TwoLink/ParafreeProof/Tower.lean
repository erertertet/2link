module

public import TwoLink.ParafreeProof.Inputs
public import TwoLink.FreeCore

/-!
# The iterated mod-p Frattini chain

All subgroups are kept inside the original discrete group. The chain is
cofinal for finite p-quotients, including when the group is not residually p.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Frattini

variable {G : Type} [Group G] (p : ℕ)

def test (H : Subgroup G) : H →* ((H →* ModChar p) → ModChar p) :=
  MonoidHom.pi fun a => a

def step (H : Subgroup G) : Subgroup G := (test p H).ker.map H.subtype

def tower (G : Type) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | n+1 => step p (tower G n)

lemma down (H : Subgroup G) : step p H ≤ H := by
  rintro x ⟨a,_,rfl⟩
  exact a.property

lemma member (H : Subgroup G) (u : H) :
    (u : G) ∈ step p H ↔ ∀ a : H →* ModChar p, a u = 1 := by
  constructor
  · rintro ⟨v,hv,h⟩ a
    obtain rfl := Subtype.ext (show (v : G) = u from h)
    exact congrFun (MonoidHom.mem_ker.mp hv) a
  · intro h
    exact ⟨u,MonoidHom.mem_ker.mpr (funext h),rfl⟩

lemma step_normal (H : Subgroup G) [H.Normal] : (step p H).Normal := by
  constructor
  intro u hu g
  let v : H := ⟨u,down p H hu⟩
  let e : H ≃* H := MulAut.conjNormal g
  exact (member p H (e v)).mpr fun a => (member p H v).mp hu (a.comp e.toMonoidHom)

instance normal (G : Type) [Group G] (n : ℕ) : (tower p G n).Normal := by
  induction n with
  | zero => rw [tower]; infer_instance
  | succ n ih => exact step_normal p _

lemma power (g : G) (n : ℕ) : g^(p^n) ∈ tower p G n := by
  induction n with
  | zero => rw [tower]; exact Subgroup.mem_top _
  | succ n ih =>
    let a : tower p G n := ⟨_,ih⟩
    rw [tower,pow_succ,pow_mul]
    apply (member p _ (a^p)).mpr
    intro f
    apply Multiplicative.toAdd.injective
    simp [map_pow,nsmul_eq_mul]

variable [Fact p.Prime]

lemma step_index (H : Subgroup G) [Group.FG H] : ∃ k, (step p H).relIndex H = p^k := by
  have : Finite (H →* ModChar p) := finite_hom_of_fg
  have hp : IsPGroup p ((H →* ModChar p) → ModChar p) :=
    IsPGroup.of_card (n := Nat.card (H →* ModChar p)) (by rw [Nat.card_fun,card_modChar])
  change ∃ k, (((test p H).ker.map H.subtype).comap H.subtype).index = p^k
  rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective,Subgroup.index_ker]
  exact IsPGroup.iff_card.mp (hp.to_subgroup _)

lemma index (G : Type) [Group G] [Group.FG G] (n : ℕ) :
    ∃ k, (tower p G n).index = p^k := by
  induction n with
  | zero => exact ⟨0,by simp [tower]⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    have : (tower p G n).FiniteIndex := ⟨hk ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨l,hl⟩ := step_index p (tower p G n)
    exact ⟨l+k,by rw [tower,← Subgroup.relIndex_mul_index (down p _),hl,hk,pow_add]⟩

instance finite (G : Type) [Group G] [Group.FG G] (n : ℕ) : (tower p G n).FiniteIndex := by
  obtain ⟨k,hk⟩ := index p G n
  exact ⟨hk ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The central order p reduction puts every finite p-quotient below
a level of the chain. -/
theorem cofinal {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (f : G →* Q) :
    ∃ n, tower p G n ≤ f.ker := by
  classical
  generalize hcard : Nat.card Q = k
  induction k using Nat.strong_induction_on generalizing Q with
  | ind k ih =>
    cases subsingleton_or_nontrivial Q with
    | inl => exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩
    | inr =>
      obtain ⟨Z,hZ,hz⟩ := central_order_p hQ
      have : Z.Normal := Subgroup.normal_of_le_center hZ
      let q := QuotientGroup.mk' Z
      have lt : Nat.card (Q ⧸ Z) < k := by
        rw [← hcard,← Z.index_mul_card,hz,← Subgroup.index_eq_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Z.index_ne_zero) (Fact.out : p.Prime).one_lt
      obtain ⟨n,hn⟩ := ih _ lt (hQ.to_quotient Z) (q.comp f) rfl
      let b : tower p G n →* Z := (f.comp (tower p G n).subtype).codRestrict Z
        (fun w => (QuotientGroup.eq_one_iff _).mp (hn w.property))
      let e := mulEquivOfPrimeCardEq hz (card_modChar p)
      refine ⟨n+1,fun g hg => ?_⟩
      let u : tower p G n := ⟨g,down p _ hg⟩
      have eq := (member p _ u).mp hg (e.toMonoidHom.comp b)
      exact congrArg Z.subtype (show b u = 1 from e.injective (eq.trans (map_one e).symm))

theorem separating (h : ResiduallyP p G) (g : G) (hg : ∀ n, g ∈ tower p G n) : g = 1 := by
  by_contra hn
  obtain ⟨Q,_,_,hQ,f,hf⟩ := h g hn
  obtain ⟨n,h₁⟩ := cofinal p hQ f
  exact hf (h₁ (hg n))

end TwoLink.Algebra.Frattini
