module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Central lifting from vanishing integral second homology

We use the inhomogeneous bar complex. A cocycle vanishes on 2-cycles when H₂ is
zero. To split off the 1-boundaries, we lift the canonical homomorphism into
C₁/B₁ to a homomorphism into C₁ using a basis of the abelianization.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

open Finsupp

variable {G : Type} [Group G] {ι : Type} {μ : ι → G}

/-- Integral group homology in degree two vanishes, with trivial action. -/
def H2Zero (G : Type) [Group G] : Prop :=
  Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 2)

/-- The images of these elements give a basis of the abelianization. -/
def AbelianBasis (μ : ι → G) : Prop :=
  Function.Bijective (Group.Abelianization.map (FreeGroup.lift μ))

/-- Evaluation at the given elements determines an arbitrary map into an
abelian group, with no restrictions on the chosen values. -/
theorem AbelianBasis.eval (hμ : AbelianBasis μ) (A : Type) [CommGroup A] :
    Function.Bijective (fun f : G →* A => fun i => f (μ i)) := by
  let j : FreeGroup ι →* G := FreeGroup.lift μ
  let e := MulEquiv.ofBijective (Group.Abelianization.map j) hμ
  have hi (i : ι) : e (Group.Abelianization.of (FreeGroup.of i)) =
      Group.Abelianization.of (μ i) := by
    exact congrArg Group.Abelianization.of (FreeGroup.lift_apply_of (f := μ) (x := i))
  constructor
  · intro f g h
    apply Group.Abelianization.lift.injective
    have he : (Group.Abelianization.lift f).comp e.toMonoidHom =
        (Group.Abelianization.lift g).comp e.toMonoidHom := by
      apply Group.Abelianization.hom_ext
      apply FreeGroup.ext_hom
      intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi,
        Group.Abelianization.lift_apply_of]
      exact congrFun h i
    exact MonoidHom.ext fun x => by
      obtain ⟨y, rfl⟩ := e.surjective x
      exact DFunLike.congr_fun he y
  · intro v
    refine ⟨(Group.Abelianization.lift (FreeGroup.lift v)).comp
      (e.symm.toMonoidHom.comp Group.Abelianization.of), ?_⟩
    funext i
    change Group.Abelianization.lift (FreeGroup.lift v) (e.symm (Group.Abelianization.of (μ i))) = _
    rw [← hi, e.symm_apply_apply, Group.Abelianization.lift_apply_of, FreeGroup.lift_apply_of]

namespace Bar

abbrev C₁ (G : Type) := G →₀ ℤ
abbrev C₂ (G : Type) := G × G →₀ ℤ
abbrev C₃ (G : Type) := G × G × G →₀ ℤ

def d₂ (G : Type) [Group G] : C₂ G →ₗ[ℤ] C₁ G :=
  (groupHomology.d₂₁ (Rep.trivial ℤ G ℤ)).hom

def d₃ (G : Type) [Group G] : C₃ G →ₗ[ℤ] C₂ G :=
  (groupHomology.d₃₂ (Rep.trivial ℤ G ℤ)).hom

theorem d₂_single (x y : G) :
    d₂ G (single (x,y) 1) = single y 1 - single (x*y) 1 + single x 1 :=
  groupHomology.d₂₁_single (A := Rep.trivial ℤ G ℤ) (x,y) (1 : ℤ)

theorem d₃_single (x y z : G) (n : ℤ) :
    d₃ G (single (x,y,z) n) =
      single (y,z) n - single (x*y,z) n + single (x,y*z) n - single (x,y) n :=
  groupHomology.d₃₂_single (A := Rep.trivial ℤ G ℤ) (x,y,z) n

theorem exact_at_two (h : H2Zero G) (a : C₂ G) (ha : d₂ G a = 0) :
    ∃ b : C₃ G, d₃ G b = a := by
  let c : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ) := ⟨a, ha⟩
  exact (groupHomology.H2π_eq_zero_iff c).mp (h.elim _ _)

/-- The class of [g] in C₁/B₁ is additive as a function of g. -/
def generator (G : Type) [Group G] :
    G →* Multiplicative (C₁ G ⧸ LinearMap.range (d₂ G)) where
  toFun g := Multiplicative.ofAdd (Submodule.Quotient.mk (single g (1 : ℤ)))
  map_one' := by
    apply Multiplicative.ofAdd.injective
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨single (1, 1) 1, by simp [d₂_single]⟩
  map_mul' g h := by
    apply Multiplicative.ofAdd.injective
    change (LinearMap.range (d₂ G)).mkQ (single (g*h) 1) =
      (LinearMap.range (d₂ G)).mkQ (single g 1) + (LinearMap.range (d₂ G)).mkQ (single h 1)
    rw [← map_add]
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨-single (g,h) 1, by rw [map_neg, d₂_single]; abel⟩

/-- Choose a chain filling [x] minus a homomorphic lift of its class. -/
theorem filling (hμ : AbelianBasis μ) :
    ∃ (ℓ : G →* Multiplicative (C₁ G)) (τ : G → C₂ G), ∀ x : G,
      d₂ G (τ x) = single x 1 - (ℓ x).toAdd := by
  obtain ⟨ℓ,hℓ⟩ := (hμ.eval (Multiplicative (C₁ G))).surjective
    (fun i => Multiplicative.ofAdd (single (μ i) (1 : ℤ)))
  let π := (LinearMap.range (d₂ G)).mkQ.toAddMonoidHom.toMultiplicative
  have hp : generator G = π.comp ℓ := by
    apply (hμ.eval _).injective
    funext i
    change generator G (μ i) = π (ℓ (μ i))
    rw [show ℓ (μ i) = _ from congrFun hℓ i]
    rfl
  have hex (x : G) : ∃ t : C₂ G, d₂ G t = single x 1 - (ℓ x).toAdd := by
    apply (Submodule.Quotient.eq (LinearMap.range (d₂ G))).mp
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hp x)
  exact ⟨ℓ, fun x => (hex x).choose, fun x => (hex x).choose_spec⟩

variable {A : Type} [AddCommGroup A]

theorem cocycle_zero (h : H2Zero G) (c : G → G → A)
    (hc : ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z))
    (a : C₂ G) (ha : d₂ G a = 0) :
    linearCombination ℤ (Function.uncurry c) a = 0 := by
  obtain ⟨b, rfl⟩ := exact_at_two h a ha
  clear ha
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => rw [map_add, map_add, hb, hb', add_zero]
  | single p n =>
    obtain ⟨x,y,z⟩ := p
    rw [d₃_single]
    simp only [map_sub, map_add, linearCombination_single, Function.uncurry]
    rw [← smul_sub, ← smul_add, ← smul_sub,
      show c y z - c (x*y) z + c x (y*z) - c x y = 0 by
        rw [show c y z - c (x*y) z + c x (y*z) - c x y =
          (c y z + c x (y*z)) - (c x y + c (x*y) z) by abel, hc, sub_self], smul_zero]

/-- With H₂ = 0 and a free abelianization, every central cocycle is a coboundary. -/
theorem coboundary (hμ : AbelianBasis μ) (h : H2Zero G)
    (c : G → G → A) (hc : ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)) :
    ∃ b : G → A, ∀ x y, b x + b y = c x y + b (x*y) := by
  obtain ⟨ℓ,τ,hτ⟩ := filling hμ
  refine ⟨fun x => linearCombination ℤ (Function.uncurry c) (τ x), fun x y => ?_⟩
  have hk : d₂ G ((τ x + τ y) - (single (x,y) 1 + τ (x*y))) = 0 := by
    rw [map_sub, map_add, map_add, d₂_single, hτ, hτ, hτ, map_mul]
    change _ + _ - (_ + (single (x*y) 1 - ((ℓ x).toAdd + (ℓ y).toAdd))) = 0
    abel
  have he := cocycle_zero h c hc _ hk
  rw [map_sub, sub_eq_zero, map_add, map_add, linearCombination_single, one_smul] at he
  exact he

end Bar

section Central

variable {H : Type} [Group H]

open Subgroup (center)

abbrev centerCommGroup (H : Type) [Group H] : CommGroup (center H) :=
  { (inferInstance : Group (center H)) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x) }

theorem central_product (a b : center H) (x y : H) :
    ((a : H) * x) * ((b : H) * y) = ((a * b : center H) : H) * (x * y) := by
  have hc := Subgroup.mem_center_iff.mp b.property x
  rw [Subgroup.coe_mul, ← mul_assoc, mul_assoc (a : H) x, hc, ← mul_assoc, mul_assoc]

/-- A homomorphism to a group modulo its center lifts if the source has
free abelianization and trivial integral second homology. -/
theorem lift_center (hμ : AbelianBasis μ) (h : H2Zero G) (f : G →* H ⧸ center H) :
    ∃ F : G →* H, ∀ x, QuotientGroup.mk' (center H) (F x) = f x := by
  let π := QuotientGroup.mk' (center H)
  choose s hs using fun x => QuotientGroup.mk'_surjective (center H) (f x)
  have hz (x y : G) : s x * s y / s (x*y) ∈ center H := by
    apply QuotientGroup.eq_iff_div_mem.mp
    change π (s x * s y) = π (s (x*y))
    rw [map_mul, show π (s x) = _ from hs x, show π (s y) = _ from hs y,
      show π (s (x*y)) = _ from hs (x*y), map_mul]
  let c (x y : G) : center H := ⟨_, hz x y⟩
  have hc (x y : G) : (c x y : H) * s (x*y) = s x * s y := div_mul_cancel _ _
  have hassoc (x y z : G) : c x y * c (x*y) z = c y z * c x (y*z) := by
    apply Subtype.ext
    apply mul_right_cancel (b := s (x*y*z))
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc (c x y : H),
      hc, ← mul_assoc, hc, mul_assoc (c y z : H), mul_assoc x, hc,
      ← mul_assoc, ← Subgroup.mem_center_iff.mp (c y z).property (s x), mul_assoc,
      mul_assoc (s x) (c y z : H), hc]
  let _ := centerCommGroup H
  obtain ⟨b,hb⟩ := Bar.coboundary hμ h (fun x y => Additive.ofMul (c x y))
    (fun x y z => congrArg Additive.ofMul (hassoc x y z))
  let B (x : G) := (b x).toMul
  have hB (x y : G) : (B x)⁻¹ * (B y)⁻¹ * c x y = (B (x*y))⁻¹ := by
    have hxy : B x * B y = c x y * B (x*y) := congrArg Additive.toMul (hb x y)
    rw [mul_comm (B x)⁻¹, ← mul_inv_rev, hxy, mul_inv_rev, inv_mul_cancel_right]
  let F (x : G) : H := ((B x)⁻¹ : center H) * s x
  have hmul (x y : G) : F (x*y) = F x * F y := by
    unfold F
    rw [central_product, ← hc, ← mul_assoc, ← Subgroup.coe_mul, hB]
  refine ⟨MonoidHom.mk' F hmul, fun x => ?_⟩
  change π (((B x)⁻¹ : center H) * s x) = _
  have ht : π ((B x)⁻¹ : center H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((B x)⁻¹ : center H).property
  rw [map_mul, ht, one_mul]
  exact hs x

end Central

end TwoLink.Algebra
