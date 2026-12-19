module

public import TwoLink.FreeOver

/-!
# A transversal adapted to a subgroup

For C, B ≤ G, choose representatives of G/C so that all representatives
on each B-orbit belong to the same right coset of B. The Schreier
elements for letters in B then take values in a single conjugate of B
on that orbit.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {G : Type} [Group G]

def origin (C : Subgroup G) : G ⧸ C := ↑(1 : G)

lemma smul_origin (C : Subgroup G) (g : G) : g • origin C = (g : G ⧸ C) := by
  change (↑(g*1) : G ⧸ C) = _
  rw [mul_one]

lemma fix_origin {C : Subgroup G} {c : G} (h : c ∈ C) : c • origin C = origin C := by
  rw [smul_origin, origin, QuotientGroup.eq, mul_one, C.inv_mem_iff]
  exact h

structure Adapted (C B : Subgroup G) where
  rep : G ⧸ C → G
  label : G ⧸ C → G
  proj : ∀ x, (rep x : G ⧸ C) = x
  base : rep (origin C) = 1
  baseLabel : label (origin C) = 1
  stable : ∀ (b : G), b ∈ B → ∀ x, label (b • x) = label x
  in_coset : ∀ x, rep x * label x ∈ B

namespace Adapted

theorem exists_adapted (C B : Subgroup G) : Nonempty (Adapted C B) := by
  classical
  let O (x : G ⧸ C) : Set (G ⧸ C) := {y | ∃ b ∈ B, (b : G) • x = y}
  have hx (x : G ⧸ C) : x ∈ O x := ⟨1,B.one_mem,one_smul _ _⟩
  have ho {b : G} (hb : b ∈ B) (x : G ⧸ C) : O (b • x) = O x := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a*b,B.mul_mem ha hb,mul_smul _ _ _⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a*b⁻¹,B.mul_mem ha (B.inv_mem hb),by rw [← mul_smul,inv_mul_cancel_right]⟩
  have pick (T : Set (G ⧸ C)) : ∃ g : G, (origin C ∈ T → g = 1) ∧
      (T.Nonempty → (g : G ⧸ C) ∈ T) := by
    by_cases he : origin C ∈ T
    · exact ⟨1,fun _ => rfl,fun _ => he⟩
    by_cases ht : T.Nonempty
    · obtain ⟨x,hxt⟩ := ht
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨g,fun h => (he h).elim,fun _ => hxt⟩
    · exact ⟨1,fun _ => rfl,fun h => (ht h).elim⟩
  choose t ht ht' using pick
  let d (x : G ⧸ C) := (t (O x))⁻¹
  have hd : d (origin C) = 1 := by
    dsimp [d]
    rw [ht _ (hx _),inv_one]
  have sec (x : G ⧸ C) : ∃ r : G, (r : G ⧸ C) = x ∧ (x = origin C → r = 1) ∧ r * d x ∈ B := by
    by_cases h : x = origin C
    · subst x
      exact ⟨1,rfl,fun _ => rfl,by rw [hd,mul_one]; exact B.one_mem⟩
    obtain ⟨b,hb,hbe⟩ := ht' (O x) ⟨x,hx x⟩
    refine ⟨b⁻¹ * t (O x),?_,fun he => (h he).elim,?_⟩
    · change b⁻¹ • (t (O x) : G ⧸ C) = x
      rw [← hbe, inv_smul_smul]
    · dsimp [d]
      rw [mul_inv_cancel_right]
      exact B.inv_mem hb
  choose r hr hr' hh using sec
  exact ⟨⟨r,d,hr,hr' _ rfl,hd,fun _ hb x => by simp only [d,ho hb x],hh⟩⟩

variable {C B : Subgroup G} (s : Adapted C B)

def step (g : G) (x : G ⧸ C) : C :=
  ⟨(s.rep x)⁻¹ * g * s.rep (g⁻¹ • x), by
    rw [mul_assoc, ← QuotientGroup.eq, s.proj]
    change x = g • (s.rep (g⁻¹ • x) : G ⧸ C)
    rw [s.proj, smul_inv_smul]⟩

lemma step_mul (g h : G) (x : G ⧸ C) :
    s.step (g*h) x = s.step g x * s.step h (g⁻¹ • x) := by
  apply Subtype.ext
  simp only [step, Subgroup.coe_mul, mul_inv_rev, mul_smul]
  group

lemma step_origin (c : C) : s.step c (origin C) = c := by
  apply Subtype.ext
  simp only [step, fix_origin (C.inv_mem c.property), s.base, inv_one, one_mul, mul_one]

lemma step_mem (b : B) (x : G ⧸ C) : (s.step b x : G) ∈ conjSub (s.label x) B := by
  have h := B.mul_mem (B.mul_mem (B.inv_mem (s.in_coset x)) b.property)
    (s.in_coset ((b : G)⁻¹ • x))
  rw [s.stable _ (B.inv_mem b.property)] at h
  rw [mem_conjSub]
  simpa only [step, mul_inv_rev, mul_assoc] using h

lemma base_orbit (g : G) (h : s.label (g⁻¹ • origin C) = 1) :
    ∃ c ∈ C, conjSub g B = conjSub c B := by
  let b := s.rep (g⁻¹ • origin C)
  have hb : b ∈ B := by
    have he := s.in_coset (g⁻¹ • origin C)
    rw [h, mul_one] at he
    exact he
  have hc : g*b ∈ C := by
    have he : (↑g⁻¹ : G ⧸ C) = b := (smul_origin _ _).symm.trans (s.proj _).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp he
  exact ⟨g*b,hc,by rw [conjSub_mul,conjSub_self hb]⟩

end Adapted
end TwoLink.Algebra
