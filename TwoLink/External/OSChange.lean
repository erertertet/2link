module

public import TwoLink.External.OSLeading

/-!
# Naturality of expansion

The expansion commutes with conjugation, provided the direction on the
source is pulled back by the same conjugation. Restriction to a subgroup
commutes with expansion without any hypothesis on index.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries

variable {p : ℕ} {G D : Type} [Group G] [DivisionRing D] {U V : Subgroup G}
  {r : Realization p G D} {d : D}

def conjR (r : Realization p G D) (g : G) : D →+* D where
  toFun x := r.ρ g * x * r.ρ g⁻¹
  map_one' := by rw [mul_one,← map_mul,mul_inv_cancel,map_one]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add,add_mul]
  map_mul' x y := by
    simp only [mul_assoc]
    rw [← mul_assoc (r.ρ g⁻¹) (r.ρ g),← map_mul,inv_mul_cancel,map_one,one_mul]

lemma conj_scalar (r : Realization p G D) (g : G) (c : ZMod p) :
    conjR r g (r.k c) = r.k c := by
  change r.ρ g * r.k c * r.ρ g⁻¹ = _
  rw [← (r.commute c g).eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

lemma conj_rho (r : Realization p G D) (g x : G) :
    conjR r g (r.ρ x) = r.ρ (g*x*g⁻¹) := by
  rw [map_mul,map_mul]
  rfl

lemma conj_mem [U.Normal] (g : G) (h : d ∈ r.divClosure U) :
    conjR r g d ∈ r.divClosure U :=
  conjugate (fun x hx => Subgroup.Normal.conj_mem x hx g) h

variable {Q : Type} [CommGroup Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]

/-- Act on the coefficients only. -/
def mapSeries (Q : Type) [CommGroup Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]
    (f : D →+* D) : Series Q D →+* Series Q D where
  toFun x := ⟨fun q => f (x.val q),by
    apply (ordered x).mono
    intro q h
    exact fun e => h (show f (x.val q) = 0 by rw [e,map_zero])⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_one' := by
    apply Subtype.ext
    funext q
    change f ((mon 1 1 : Series Q D).val q) = (mon 1 1 : Series Q D).val q
    rw [coeff_mon]
    split <;> simp
  map_add' x y := Subtype.ext (funext fun q => map_add f (x.val q) (y.val q))
  map_mul' x y := by
    apply Subtype.ext
    funext q
    change f ((x*y).val q) = ∑ᶠ a, f (x.val a) * f (y.val (a⁻¹*q))
    rw [coeff_mul,map_finsum f (finite x y q)]
    simp only [map_mul]

lemma mapSeries_mon (f : D →+* D) (q : Q) (a : D) :
    mapSeries Q f (mon q a) = mon q (f a) := by
  apply Subtype.ext
  funext u
  change f ((mon q a).val u) = _
  rw [coeff_mon,coeff_mon]
  split <;> simp

theorem expand_conj [U.Normal] (hl : r.Linnell) (π τ : U →* Q) (g : G)
    (hp : ∀ x : U, π (MulAut.conjNormal g x) = τ x) (hd : d ∈ r.divClosure U) :
    expand r π (conjR r g d) = mapSeries Q (conjR r g) (expand r τ d) := by
  unfold Realization.divClosure at hd
  induction hd using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c,rfl⟩|⟨v,hv,rfl⟩
    · have h (f : U →* Q) : Piece r f 1 (r.k c) := Piece.one_iff.mpr (scalar_mem _ _ _)
      rw [conj_scalar,expand_piece hl (h π),expand_piece hl (h τ),mapSeries_mon,conj_scalar]
    · let u : U := ⟨v,hv⟩
      rw [conj_rho]
      change expand r π (r.ρ (MulAut.conjNormal g u)) =
        mapSeries Q (conjR r g) (expand r τ (r.ρ u))
      rw [expand_piece hl (Piece.atom _ π _),expand_piece hl (Piece.atom _ τ _),
        mapSeries_mon,hp,conj_rho,MulAut.conjNormal_apply]
  | one => rw [map_one,expand_one hl,expand_one hl,map_one]
  | add _ _ ha hb h k =>
    rw [map_add,expand_add hl _ (conj_mem g ha) (conj_mem g hb),
      expand_add hl _ ha hb,map_add,h,k]
  | neg _ ha h => rw [map_neg,expand_neg hl _ (conj_mem g ha),expand_neg hl _ ha,map_neg,h]
  | mul _ _ ha hb h k =>
    rw [map_mul,expand_mul hl _ (conj_mem g ha) (conj_mem g hb),
      expand_mul hl _ ha hb,map_mul,h,k]
  | inv _ ha h => rw [map_inv₀,expand_inv hl _ (conj_mem g ha),expand_inv hl _ ha,map_inv₀,h]

theorem expand_restrict (hl : r.Linnell) (π : U →* Q) (τ : V →* Q) (h : V ≤ U)
    (hp : ∀ x : V, π (Subgroup.inclusion h x) = τ x) (hd : d ∈ r.divClosure V) :
    expand r π d = expand r τ d := by
  unfold Realization.divClosure at hd
  induction hd using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c,rfl⟩|⟨v,hv,rfl⟩
    · rw [expand_piece hl (show Piece r π 1 (r.k c) from Piece.one_iff.mpr (scalar_mem _ _ _)),
        expand_piece hl (show Piece r τ 1 (r.k c) from Piece.one_iff.mpr (scalar_mem _ _ _))]
    · let u : V := ⟨v,hv⟩
      change expand r π (r.ρ (Subgroup.inclusion h u)) = expand r τ (r.ρ u)
      rw [expand_piece hl (Piece.atom _ π (Subgroup.inclusion h u)),
        expand_piece hl (Piece.atom _ τ u),hp]
      rfl
  | one => rw [expand_one hl,expand_one hl]
  | add _ _ ha hb e k =>
    rw [expand_add hl _ (div_mono _ h ha) (div_mono _ h hb),expand_add hl _ ha hb,e,k]
  | neg _ ha e =>
    rw [expand_neg hl _ (div_mono _ h ha),expand_neg hl _ ha,e]
  | mul _ _ ha hb e k =>
    rw [expand_mul hl _ (div_mono _ h ha) (div_mono _ h hb),expand_mul hl _ ha hb,e,k]
  | inv _ ha e =>
    rw [expand_inv hl _ (div_mono _ h ha),expand_inv hl _ ha,e]

end TwoLink.Algebra.Published.OS
