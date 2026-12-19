module

public import TwoLink.MinimalIntersection
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Separating the minimal pieces by characters

Each minimal piece inside a fixed core has a character of that core
which is nonzero on it and vanishes on all other minimal pieces up to
ambient conjugacy. Consequently each automorphism acts periodically
on the conjugacy class of a minimal piece.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {N : Type} [Group N] {B C D E : Subgroup N} {p : ℕ}

def Sees (f : E →* ModChar p) (C : Subgroup N) : Prop :=
  ∃ x : E, (x : N) ∈ C ∧ f x ≠ 1

def ExtendsOnPieces (p : ℕ) (D E : Subgroup N) : Prop :=
  ∀ f : D →* ModChar p, ∃ g : E →* ModChar p,
    (∀ x : D, ∀ y : E, (x : N) = y → g y = f x) ∧
    ∀ S : Subgroup N, MinimalPiece p S → S ≤ E → Sees g S →
      ∃ u : N, conjSub u S ≤ D ∧ Sees f (conjSub u S)

lemma ExtendsOnPieces.trans (h : ExtendsOnPieces p C D) (k : ExtendsOnPieces p D E)
    (le : C ≤ D) : ExtendsOnPieces p C E := by
  intro f
  obtain ⟨g,hg,hs⟩ := h f
  obtain ⟨a,ha,ht⟩ := k g
  refine ⟨a,?_,?_⟩
  · intro x y he
    exact (ha ⟨_,le x.property⟩ y he).trans (hg x _ rfl)
  · intro S hm he hv
    obtain ⟨u,hu,hv'⟩ := ht S hm he hv
    obtain ⟨v,hv,hv''⟩ := hs _ (hm.moveBy (MulAut.conj u)) hu hv'
    exact ⟨v*u, by rwa [conjSub_mul], by rwa [conjSub_mul]⟩

variable [Fact p.Prime]

theorem Core.extend_inter (hb : Core B) (sep : ResiduallyP p N) (E : Subgroup N) :
    ExtendsOnPieces p (E ⊓ B) E := by
  obtain ⟨_,_,hz⟩ := hb.splitting
  obtain ⟨r,hr,hoff⟩ := hz.retract E
  intro f
  let a := f.comp r
  have agree (x : ↥(E ⊓ B)) (y : E) (he : (x : N) = y) : a y = f x := by
    have hy : y = ⟨_,x.property.1⟩ := Subtype.ext he.symm
    rw [hy]
    exact congrArg f (hr x)
  refine ⟨a,agree,?_⟩
  rintro S hm hs ⟨x,hx,hax⟩
  obtain ⟨g,hg⟩ := hm.in_conjugate sep hb
  obtain ⟨u,hu,hgu⟩ : ∃ u ∈ E, conjSub g B = conjSub u B := by
    by_contra he
    apply hax
    change f (r x) = 1
    rw [hoff _ he x (hg hx), map_one]
  rw [hgu] at hg
  have le : conjSub u⁻¹ S ≤ E ⊓ B := by
    have h₁ : conjSub u⁻¹ S ≤ conjSub u⁻¹ E := move_mono _ hs
    rw [conjSub_self (E.inv_mem hu)] at h₁
    have h₂ : conjSub u⁻¹ S ≤ conjSub u⁻¹ (conjSub u B) := move_mono _ hg
    rw [← conjSub_mul, inv_mul_cancel, conjSub_one] at h₂
    exact le_inf h₁ h₂
  let y : E := (⟨u,hu⟩ : E)⁻¹ * x * ⟨u,hu⟩
  have hy : (y : N) ∈ conjSub u⁻¹ S := by
    simpa only [y, conjSub, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conj_apply, inv_inv] using move_mem (MulAut.conj u⁻¹) hx
  refine ⟨u⁻¹,le,⟨_,le hy⟩,hy,?_⟩
  rw [← agree _ y rfl]
  change a ((⟨u,hu⟩ : E)⁻¹ * x * ⟨u,hu⟩) ≠ 1
  rw [map_mul, map_mul, map_inv, mul_comm _ (a x), inv_mul_cancel_right]
  exact hax

theorem Piece.extend_inter (h : Piece D) (sep : ResiduallyP p N) (E : Subgroup N) :
    ExtendsOnPieces p (E ⊓ D) E := by
  induction h with
  | single hb => exact hb.extend_inter sep E
  | inter hd hb ih =>
    rw [← inf_assoc]
    exact (hb.extend_inter sep _).trans ih inf_le_left

theorem MinimalPiece.separate (h : MinimalPiece p C) (sep : ResiduallyP p N) (hc : C ≤ B) :
    ∃ a : B →* ModChar p, Sees a C ∧
      ∀ D, MinimalPiece p D → D ≤ B → Sees a D → ∃ g, conjSub g D = C := by
  have he := h.piece.extend_inter sep B
  rw [inf_eq_right.mpr hc] at he
  obtain ⟨f,hf⟩ := (sep.subgroup C).nonzero_char h.nonfree
  obtain ⟨a,ha,hs⟩ := he f
  refine ⟨a,?_,?_⟩
  · by_contra hn
    apply hf
    apply MonoidHom.ext
    intro x
    by_contra hx
    exact hn ⟨⟨_,hc x.property⟩,x.property,by rw [ha x _ rfl]; exact hx⟩
  · intro D hd le hv
    obtain ⟨u,hu,_⟩ := hs D hd le hv
    exact ⟨u,h.eq_of_le sep (hd.moveBy (MulAut.conj u)) hu⟩

/-- Any infinite sequence of minimal pieces has two conjugate entries. -/
theorem repeated_piece (sep : ResiduallyP p N) (hb : Core B)
    (A : ℕ → Subgroup N) (ha : ∀ i, MinimalPiece p (A i)) :
    ∃ i j : ℕ, i ≠ j ∧ ∃ g, conjSub g (A i) = A j := by
  have := hb.fg
  have : Finite (B →* ModChar p) := finite_hom_of_fg
  choose v hv using fun n => (ha n).in_conjugate sep hb
  let D (n : ℕ) := conjSub (v n)⁻¹ (A n)
  have hd (n : ℕ) : MinimalPiece p (D n) := (ha n).moveBy (MulAut.conj _)
  have le (n : ℕ) : D n ≤ B := by
    have hx : D n ≤ conjSub (v n)⁻¹ (conjSub (v n) B) := move_mono _ (hv n)
    rwa [← conjSub_mul, inv_mul_cancel, conjSub_one] at hx
  choose f hf hu using fun n => (hd n).separate sep (le n)
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨g,hg⟩ := hu j (D i) (hd i) (le i) (he ▸ hf i)
  refine ⟨i,j,hij,v j * (g * (v i)⁻¹),?_⟩
  rw [conjSub_mul, conjSub_mul g, show conjSub g (conjSub (v i)⁻¹ (A i)) = D j from hg]
  unfold D
  rw [← conjSub_mul,mul_inv_cancel,conjSub_one]

end TwoLink.Algebra
