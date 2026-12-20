module

public import TwoLink.External.OSCommon

/-!
# One step of the invariant ring construction

All ordered realizations with the indicated kernel are used. This avoids
any choice of order invariant under the ambient group. Inversion only
requires the finitely many first coefficients to be invertible one level
down the tower.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries

variable {p : ℕ} {G D Q P : Type} [Group G] [DivisionRing D] [CommGroup Q] [CommGroup P]
  {r : Realization p G D} {U V : Subgroup G} {π : U →* Q} {d : D}

structure Invariant (r : Realization p G D) (V : Subgroup G) where
  ring : Subring D
  inside : ∀ {a}, a ∈ ring → a ∈ r.divClosure V
  scalars : ∀ c, r.k c ∈ ring
  atoms : ∀ g ∈ V, r.ρ g ∈ ring
  stable : ∀ g a, a ∈ ring → conjR r g a ∈ ring

namespace Invariant

variable (R : Invariant r V)

def Tag (π : U →* Q) (q : Q) (a : D) : Prop :=
  a = 0 ∨ ∃ g : U, π g = q ∧ a * r.ρ (g : G)⁻¹ ∈ R.ring

variable {R} {q w : Q} {a b : D}

lemma Tag.at_rep (hk : kernel π = V) (g : U) (hg : π g = q) (ha : R.Tag π q a) :
    a * r.ρ (g : G)⁻¹ ∈ R.ring := by
  rcases ha with rfl|⟨v,hv,h⟩
  · rw [zero_mul]; exact R.ring.zero_mem
  have hm : (↑(v*g⁻¹) : G) ∈ V := by
    rw [← hk,mem_kernel,map_mul,hv,map_inv,hg,mul_inv_cancel]
  have he := R.ring.mul_mem h (R.atoms _ hm)
  rwa [mul_assoc,← map_mul,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_left] at he

lemma Tag.add (hk : kernel π = V) (ha : R.Tag π q a) (hb : R.Tag π q b) :
    R.Tag π q (a+b) := by
  by_cases h : a = 0
  · rwa [h,zero_add]
  obtain ⟨g,hg,he⟩ := ha.resolve_left h
  exact Or.inr ⟨g,hg,by rw [add_mul]; exact R.ring.add_mem he (hb.at_rep hk g hg)⟩

lemma Tag.neg (ha : R.Tag π q a) : R.Tag π q (-a) := by
  rcases ha with rfl|⟨g,hg,h⟩
  · exact Or.inl neg_zero
  exact Or.inr ⟨g,hg,by rw [neg_mul]; exact R.ring.neg_mem h⟩

lemma Tag.mul (ha : R.Tag π q a) (hb : R.Tag π w b) : R.Tag π (q*w) (a*b) := by
  rcases ha with rfl|⟨g,hg,h⟩
  · exact Or.inl (zero_mul _)
  rcases hb with rfl|⟨v,hv,k⟩
  · exact Or.inl (mul_zero _)
  subst q w
  refine Or.inr ⟨g*v,map_mul _ _ _,?_⟩
  have hk : r.ρ g * (b * r.ρ (v : G)⁻¹) * r.ρ (g : G)⁻¹ ∈ R.ring := R.stable g _ k
  have hm := R.ring.mul_mem h hk
  rw [Subgroup.coe_mul,mul_inv_rev,map_mul]
  simp only [mul_assoc] at hm ⊢
  rw [← mul_assoc (r.ρ (g : G)⁻¹) (r.ρ g),← map_mul,inv_mul_cancel,map_one,one_mul] at hm
  exact hm

lemma Tag.inverse (g : U) (hg : π g = q) (h : (a * r.ρ (g : G)⁻¹)⁻¹ ∈ R.ring) :
    R.Tag π q⁻¹ a⁻¹ := by
  subst q
  refine Or.inr ⟨g⁻¹,map_inv _ _,?_⟩
  have hm : r.ρ (g : G)⁻¹ * (a * r.ρ (g : G)⁻¹)⁻¹ * r.ρ ((g : G)⁻¹)⁻¹ ∈ R.ring :=
    R.stable (g : G)⁻¹ _ h
  rw [Subgroup.coe_inv,inv_inv]
  rwa [inv_inv,mul_inv_rev,← map_inv,inv_inv,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    at hm

def layers (R : Invariant r V) (π : U →* Q) (hk : kernel π = V) : Layers Q D where
  atDegree q :=
    { carrier := {a | R.Tag π q a}
      zero_mem' := Or.inl rfl
      add_mem' := Tag.add hk
      neg_mem' := Tag.neg }
  one := Or.inr ⟨1,map_one _,by simp⟩
  mul := Tag.mul

def Good (R : Invariant r V) (U : Subgroup G) (d : D) : Prop :=
  d ∈ r.divClosure U ∧
    ∀ (Q : Type) [CommGroup Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]
      (π : U →* Q) (hk : kernel π = V), (R.layers π hk).Has (expand r π d)

lemma Good.at_rep (h : R.Good U d) [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]
    (hk : kernel π = V) (g : U) :
    (expand r π d).val (π g) * r.ρ (g : G)⁻¹ ∈ R.ring :=
  Tag.at_rep hk g rfl (h.2 Q π hk _)

variable [U.Normal] [V.Normal]

omit [U.Normal] [V.Normal] in
lemma Good.add (hl : r.Linnell) (h : R.Good U a) (k : R.Good U b) : R.Good U (a+b) := by
  refine ⟨Subfield.add_mem _ h.1 k.1,?_⟩
  intro Q _ _ _ _ π hk
  rw [expand_add hl π h.1 k.1]
  exact (h.2 Q π hk).add (k.2 Q π hk)

omit [U.Normal] [V.Normal] in
lemma Good.mul (hl : r.Linnell) (h : R.Good U a) (k : R.Good U b) : R.Good U (a*b) := by
  refine ⟨Subfield.mul_mem _ h.1 k.1,?_⟩
  intro Q _ _ _ _ π hk
  rw [expand_mul hl π h.1 k.1]
  exact (h.2 Q π hk).mul (k.2 Q π hk)

omit [U.Normal] [V.Normal] in
lemma Good.neg (hl : r.Linnell) (h : R.Good U a) : R.Good U (-a) := by
  refine ⟨Subfield.neg_mem _ h.1,?_⟩
  intro Q _ _ _ _ π hk
  rw [expand_neg hl π h.1]
  exact (h.2 Q π hk).neg

lemma Good.conj (hl : r.Linnell) (h : R.Good U a) (g : G) : R.Good U (conjR r g a) := by
  refine ⟨conj_mem g h.1,?_⟩
  intro Q _ _ _ _ π hk q
  let τ := π.comp (MulAut.conjNormal g : MulAut U).toMonoidHom
  have he (x : U) : π (MulAut.conjNormal g x) = τ x := rfl
  have ht : kernel τ = V := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hv' : g*(v : G)*g⁻¹ ∈ V := by
        rw [← hk]
        exact (mem_kernel π (MulAut.conjNormal g v)).mpr hv
      simpa [mul_assoc] using Subgroup.Normal.conj_mem _ hv' g⁻¹
    · intro hx
      have hx' : x ∈ U := kernel_le π (by rwa [hk])
      let v : U := ⟨x,hx'⟩
      refine ⟨v,MonoidHom.mem_ker.mpr ?_,rfl⟩
      rw [← he,← mem_kernel,hk]
      exact Subgroup.Normal.conj_mem _ hx g
  rw [expand_conj hl π τ g he h.1]
  have tag : R.Tag τ q ((expand r τ a).val q) := h.2 Q τ ht q
  change R.Tag π q (conjR r g ((expand r τ a).val q))
  rcases tag with hz|⟨v,hv,hk'⟩
  · exact Or.inl (by rw [hz,map_zero])
  refine Or.inr ⟨MulAut.conjNormal g v,hv,?_⟩
  have hm := R.stable g _ hk'
  rw [map_mul,conj_rho] at hm
  rw [MulAut.conjNormal_apply,mul_inv_rev,inv_inv,mul_inv_rev,← mul_assoc]
  exact hm


def step (hl : r.Linnell) (U : Subgroup G) [U.Normal] (R : Invariant r V) : Invariant r U where
  ring :=
    { carrier := {a | R.Good U a}
      zero_mem' := by
        refine ⟨Subfield.zero_mem _,?_⟩
        intro Q _ _ _ _ π hk q
        rw [expand_zero hl]
        exact AddSubgroup.zero_mem _
      one_mem' := by
        refine ⟨Subfield.one_mem _,?_⟩
        intro Q _ _ _ _ π hk
        rw [expand_one hl]
        exact Layers.one_has _
      add_mem' := Good.add hl
      neg_mem' := Good.neg hl
      mul_mem' := Good.mul hl }
  inside h := h.1
  stable g _ h := Good.conj hl h g
  scalars c := by
    refine ⟨scalar_mem _ _ _,?_⟩
    intro Q _ _ _ _ π hk
    rw [expand_piece hl (show Piece r π 1 (r.k c) from Piece.one_iff.mpr (scalar_mem _ _ _))]
    exact (R.layers π hk).mon_has (Or.inr ⟨1,map_one _,by simpa using R.scalars c⟩)
  atoms g hg := by
    refine ⟨rho_mem _ hg,?_⟩
    intro Q _ _ _ _ π hk
    have h : Piece r π (π ⟨g,hg⟩) (r.ρ g) := Piece.atom r π ⟨g,hg⟩
    rw [expand_piece hl h]
    exact (R.layers π hk).mon_has (Or.inr ⟨⟨g,hg⟩,rfl,by
      change r.ρ g * r.ρ g⁻¹ ∈ _
      rw [← map_mul,mul_inv_cancel,map_one]
      exact Subring.one_mem _⟩)

lemma step_mono (hl : r.Linnell) (U : Subgroup G) [U.Normal] {S : Invariant r V}
    (h : R.ring ≤ S.ring) : (step hl U R).ring ≤ (step hl U S).ring := by
  intro d hd
  have good : R.Good U d := hd
  refine ⟨good.1,?_⟩
  intro Q _ _ _ _ π hk q
  have t : R.Tag π q ((expand r π d).val q) := good.2 Q π hk q
  rcases t with hz|⟨g,hg,he⟩
  · exact Or.inl hz
  exact Or.inr ⟨g,hg,h he⟩

variable {σ : U →* P}

omit [U.Normal] [V.Normal] in
lemma Good.lower (h : R.Good U d) (hp : Surjective σ) (hk : kernel σ = V)
    (ha : a ∈ leading r σ hp d) : a ∈ R.ring := by
  obtain ⟨Q,grp,ord,ml,mr,τ,ht,u,_,rfl⟩ := ha
  exact h.at_rep (ht.trans hk) (surjInv hp u)

omit [U.Normal] [V.Normal] in
lemma Good.inverse (hl : r.Linnell) (h : R.Good U d) (hp : Surjective σ)
    (hk : kernel σ = V) (hi : ∀ a ∈ leading r σ hp d, a⁻¹ ∈ R.ring) :
    R.Good U d⁻¹ := by
  refine ⟨Subfield.inv_mem _ h.1,?_⟩
  intro Q _ _ _ _ π ht
  rw [expand_inv hl _ h.1]
  refine (h.2 Q π ht).inv fun q hq => ?_
  obtain ⟨g,hg⟩ := (expand_coeff hl π h.1 _).nonzero hq.1
  let he := ht.trans hk.symm
  have eq : regrade hp π he (σ g) = q := (regrade_apply hp he g).trans hg
  exact Tag.inverse (surjInv hp (σ g)) eq (hi _ ⟨Q,inferInstance,inferInstance,
    inferInstance,inferInstance,π,he,σ g,by rwa [eq],by rw [eq]⟩)

omit [U.Normal] [V.Normal] in
/-- For a finite input the leading coefficient is a translated sum over
one degree fibre. -/
lemma lead_piece (hl : r.Linnell) (hp : Surjective σ)
    (S : Finset G) (c : G → ZMod p) (u : G → G)
    (hu : ∀ v ∈ S, u v ∈ U) (hd : d = ∑ v ∈ S, r.k (c v) * r.ρ (u v))
    (ha : a ∈ leading r σ hp d) :
    ∃ (s : Finset G) (g : G), s ⊆ S ∧
      (∀ v ∈ s, u v * g⁻¹ ∈ kernel σ) ∧ a = ∑ v ∈ s, r.k (c v) * r.ρ (u v * g⁻¹) := by
  obtain ⟨Q,grp,ord,ml,mr,τ,ht,q,_,rfl⟩ := ha
  let g := surjInv hp q
  let t (v : G) : U := if h : v ∈ S then ⟨u v,hu v h⟩ else 1
  have he (v : G) (hv : v ∈ S) : (t v : G) = u v := by simp [t,hv]
  have hd' : d = ∑ v ∈ S, r.k (c v) * r.ρ (t v) :=
    hd.trans (Finset.sum_congr rfl fun v hv => by rw [he v hv])
  refine ⟨S.filter (fun v => τ (t v) = τ g),g,Finset.filter_subset _ _,?_,?_⟩
  · intro v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hv
    rw [← he _ h₁,← ht]
    exact (mem_kernel τ (t v*g⁻¹)).mpr (by rw [map_mul,map_inv,h₂,mul_inv_cancel])
  · rw [hd',expand_sum_coeff hl,Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => by
      rw [he _ (Finset.mem_filter.mp hv).1,mul_assoc,← map_mul]

end Invariant
end TwoLink.Algebra.Published.OS
