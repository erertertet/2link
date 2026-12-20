module

public import TwoLink.External.OSFlag
public import TwoLink.External.OSProjection

/-!
# Finite group-ring coefficients at the stopping depth

Restrict the successive rational abelianizations to Hₙ and take their
lexicographic product. Whenever a coefficient is nonzero in the first
grading, its section can be chosen in Kᵢ ∩ Hₙ. Removing that section
places it in the next invariant ring and in D(Kᵢ₊₁ ∩ Hₙ) at once.
Induction reaches an ordinary group ring after finitely many steps.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries

variable {p : ℕ} {G Q P D : Type} [Group G] [CommGroup Q] [CommGroup P]
  [LinearOrder Q] [LinearOrder P] [MulLeftMono Q] [MulRightMono Q]
  [MulLeftMono P] [MulRightMono P] [DivisionRing D] {U V H W : Subgroup G}
  {r : Realization p G D} {d : D}

lemma take_layer (hl : r.Linnell) (R : Invariant r V) (π : U →* Q) (τ : H →* Q)
    (hk : kernel π = V) (agree : ∀ (u : U) (x : H), (u : G) = x → π u = τ x)
    (hd : R.Good U d) (hdh : d ∈ r.divClosure (U ⊓ H)) {q : Q}
    (hne : (expand r τ d).val q ≠ 0) :
    ∃ g : H, (g : G) ∈ U ∧ τ g = q ∧
      (expand r τ d).val q * r.ρ (g : G)⁻¹ ∈ R.ring ∧
      (expand r τ d).val q * r.ρ (g : G)⁻¹ ∈ r.divClosure (V ⊓ H) := by
  let i : (U ⊓ H : Subgroup G) →* U := Subgroup.inclusion inf_le_left
  let j : (U ⊓ H : Subgroup G) →* H := Subgroup.inclusion inf_le_right
  let f := π.comp i
  have hu := expand_restrict hl π f inf_le_left (fun _ => rfl) hdh
  have hh := expand_restrict hl τ f inf_le_right
    (fun x => (agree (i x) (j x) rfl).symm) hdh
  rw [hh] at hne
  have ht := expand_coeff hl f hdh q
  obtain ⟨x,hx⟩ := ht.nonzero hne
  have hq : π (i x) = q := hx
  refine ⟨j x,x.property.1,(agree (i x) (j x) rfl).symm.trans hx,?_,?_⟩
  · have he := hd.at_rep hk (i x)
    rw [hu,hq] at he
    rw [hh]
    exact he
  rw [hh]
  apply div_mono r (show kernel f ≤ V ⊓ H from ?_) ((Piece.iff_at x hx).mp ht)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨hk.le ((mem_kernel π (i y)).mpr hy),y.property.2⟩

/-- The representative of a nonzero term can be taken inside the
current subgroup, with residual coefficient in the ordinary ring of W. -/
def FiniteLayers (r : Realization p G D) (U W : Subgroup G) (τ : H →* Q) (d : D) : Prop :=
  ∀ q, (expand r τ d).val q ≠ 0 → ∃ g : H, (g : G) ∈ U ∧ τ g = q ∧
    (expand r τ d).val q * r.ρ (g : G)⁻¹ ∈ finiteRing r W

lemma finite_step (hl : r.Linnell) (R : Invariant r V) (π : U →* Q) (τ : H →* Q)
    (σ : H →* P) (hk : kernel π = V)
    (agree : ∀ (u : U) (x : H), (u : G) = x → π u = τ x)
    (ih : ∀ a ∈ R.ring, a ∈ r.divClosure (V ⊓ H) → FiniteLayers r V W σ a)
    (hd : R.Good U d) (hdh : d ∈ r.divClosure (U ⊓ H)) :
    FiniteLayers r U W (pair τ σ) d := by
  intro z hn
  have he := expand_pair_coeff hl τ σ (div_mono r inf_le_right hdh) z
  rw [he] at hn
  let a := (expand r τ d).val (ofLex z).1
  have ha : a ≠ 0 := by
    intro hz
    change (expand r σ a).val _ ≠ _ at hn
    rw [hz,expand_zero hl] at hn
    exact hn rfl
  obtain ⟨g,hg,hτ,hr,hb⟩ := take_layer hl R π τ hk agree hd hdh ha
  let b := a * r.ρ (g : G)⁻¹
  have eq : a = b * r.ρ g := by
    unfold b
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  have eb : (expand r σ a).val (ofLex z).2 =
      (expand r σ b).val ((ofLex z).2 * (σ g)⁻¹) * r.ρ g := by
    conv_lhs => rw [eq]
    exact expand_shift hl σ (div_mono r inf_le_right hb) g _
  rw [eb] at hn
  obtain ⟨v,hv,heq,hf⟩ := ih b hr hb _ (left_ne_zero_of_mul hn)
  have vm := kernel_le π (hk.ge hv)
  have tv : τ v = 1 := (agree ⟨v,vm⟩ v rfl).symm.trans
    ((mem_kernel π ⟨v,vm⟩).mp (hk.ge hv))
  refine ⟨v*g,U.mul_mem vm hg,?_,?_⟩
  · apply ofLex.injective
    change (τ (v*g),σ (v*g)) = ofLex z
    rw [map_mul,map_mul,tv,one_mul,hτ,heq,inv_mul_cancel_right]
  rw [he,eb,Subgroup.coe_mul,mul_inv_rev,mul_assoc,← map_mul,mul_inv_cancel_left]
  exact hf

lemma finite_start (hl : r.Linnell) (τ : H →* Q) (h : ∀ x, τ x = 1)
    (hd : d ∈ finiteRing r U) (hdh : d ∈ r.divClosure (U ⊓ H)) :
    FiniteLayers r U U τ d := by
  have hp : Piece r τ 1 d := Piece.one_iff.mpr (div_mono r (by
    intro g hg
    exact (mem_kernel τ ⟨g,hg.2⟩).mpr (h _)) hdh)
  intro q hn
  rw [expand_piece hl hp,coeff_mon] at hn
  by_cases e : q = 1
  · subst q
    refine ⟨1,U.one_mem,h _,?_⟩
    rw [expand_piece hl hp,coeff_mon,ite_eq_left rfl,Subgroup.coe_one,inv_one,map_one,mul_one]
    exact hd
  exact (hn (ite_eq_right e)).elim

variable [Group.FG G] {A : RFRS G}

def Complete (hl : r.Linnell) (A : RFRS G) (n i : ℕ) (δ : Direction (A.H n)) : Prop :=
  (∀ g : A.H n, (g : G) ∈ refineGroup A i →
    (δ.π g = 1 ↔ (g : G) ∈ refineGroup A n)) ∧
  ∀ rev, let _ := (δ.orders rev).order
    let _ := (δ.orders rev).left
    let _ := (δ.orders rev).right
    ∀ d ∈ ((filtration A).level hl i (n-i)).ring,
      d ∈ r.divClosure (refineGroup A i ⊓ A.H n) →
        FiniteLayers r (refineGroup A i) (refineGroup A n) δ.π d

omit [Group.FG G] in
lemma down_le (A : RFRS G) {i n : ℕ} (hi : i ≤ n) : A.H n ≤ A.H i := by
  induction n, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans (A.down m) ih

omit [Group.FG G] in
lemma refine_le (A : RFRS G) {i n : ℕ} (hi : i ≤ n) : refineGroup A n ≤ refineGroup A i := by
  induction n, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans (refine_down A m) ih

lemma Complete.step (hl : r.Linnell) {n i : ℕ} (hi : i < n) (δ : Direction (A.H n))
    (h : Complete hl A n (i+1) δ) :
    Complete hl A n i (((Direction.rational (A.H i)).pull (down_le A hi.le)).prod δ) := by
  let u := (Direction.rational (A.H i)).pull (down_le A hi.le)
  constructor
  · intro g hg
    have hk : u.π g = 1 ↔ (g : G) ∈ refineGroup A (i+1) :=
      Direction.rational_ker _ (Subgroup.inclusion (down_le A hi.le) g)
    rw [Direction.prod_eq]
    exact ⟨fun e => (h.1 g (hk.mp e.1)).mp e.2, fun e =>
      ⟨hk.mpr (refine_le A hi e),(h.1 g (refine_le A hi e)).mpr e⟩⟩
  intro rev ord ml mr d hd hdh
  let o := (u.orders rev).order
  let l := (u.orders rev).left
  let t := (u.orders rev).right
  let o' := (δ.orders rev).order
  let l' := (δ.orders rev).left
  let t' := (δ.orders rev).right
  rw [show n-i = (n-(i+1))+1 by omega,Filtration.level] at hd
  let R := (filtration A).level hl (i+1) (n-(i+1))
  have hc : R.Good (refineGroup A i) d := hd
  let π : refineGroup A i →* u.Q := nextMap A i
  exact finite_step hl R π u.π δ.π (next_ker A i)
    (fun x y e => congrArg (Direction.rational (A.H i)).π (Subtype.ext e)) (h.2 rev) hc hdh

theorem complete (hl : r.Linnell) (A : RFRS G) {n i : ℕ} (hi : i ≤ n) :
    ∃ δ : Direction (A.H n), Complete hl A n i δ := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨Direction.integer 1,fun g h => iff_of_true rfl h,?_⟩
    intro rev ord ml mr d hd hdh
    rw [Nat.sub_self,Filtration.level] at hd
    exact finite_start hl _ (fun _ => rfl) hd hdh
  | of_succ i hi ih =>
    obtain ⟨δ,hδ⟩ := ih
    exact ⟨_,hδ.step hl hi δ⟩


namespace Complete

variable {hl : r.Linnell} {n : ℕ} {δ : Direction (A.H n)}

theorem kernel_eq (h : Complete hl A n 0 δ) : kernel δ.π = refineGroup A n := by
  ext g
  constructor
  · intro hg
    let x : A.H n := ⟨g,kernel_le _ hg⟩
    exact (h.1 x (Subgroup.mem_top _)).mp ((mem_kernel _ x).mp hg)
  intro hg
  let x : A.H n := ⟨g,refine_sub A n hg⟩
  exact (mem_kernel _ x).mpr ((h.1 x (Subgroup.mem_top _)).mpr hg)

theorem layers (h : Complete hl A n 0 δ) (rev : Bool)
    (hd : d ∈ ((filtration A).level hl 0 n).ring) (hh : d ∈ r.divClosure (A.H n)) :
    let _ := (δ.orders rev).order
    let _ := (δ.orders rev).left
    let _ := (δ.orders rev).right
    ((ordinary r (refineGroup A n)).layers δ.π h.kernel_eq).Has (expand r δ.π d) := by
  intro ord ml mr q
  change (ordinary r (refineGroup A n)).Tag δ.π q _
  by_cases hn : (expand r δ.π d).val q = 0
  · exact Or.inl hn
  obtain ⟨g,_,hg,hf⟩ := h.2 rev d hd
    (div_mono r (le_inf (show A.H n ≤ refineGroup A 0 from le_top) le_rfl) hh) q hn
  exact Or.inr ⟨g,hg,hf⟩

end Complete

end TwoLink.Algebra.Published.OS
