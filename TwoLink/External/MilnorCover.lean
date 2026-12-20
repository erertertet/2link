module

public import TwoLink.External.MilnorSpace

/-!
# The universal covering and the fundamental group of the orbit space

Translating all labels at once is a free action. A single nonzero
coordinate gives an open neighborhood disjoint from all its nontrivial
translates. The inverse of the endpoint translation reconciles the left
action with the multiplication convention for fundamental groups.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Set Filter Topology
open scoped unitInterval

variable {P : Type} [Group P]

def shift (g : P) (x : Total P) : Total P :=
  ⟨fun n a => x.val n (g⁻¹ * a),by
    constructor
    · exact fun n a b ha hb => mul_left_cancel (x.property.1 n _ _ ha hb)
    obtain ⟨n,a,ha⟩ := x.property.2
    exact ⟨n,g*a,by simpa using ha⟩⟩

instance action : MulAction P (Total P) where
  smul := shift
  one_smul x := by
    apply Subtype.ext
    funext n a
    change x.val n (1⁻¹ * a) = x.val n a
    simp
  mul_smul g h x := by
    apply Subtype.ext
    funext n a
    change x.val n ((g*h)⁻¹ * a) = x.val n (h⁻¹ * (g⁻¹ * a))
    rw [mul_inv_rev,mul_assoc]

theorem smul_coord (g : P) (x : Total P) (n : ℕ) (a : P) :
    (g • x).val n a = x.val n (g⁻¹ * a) := rfl

instance action_cont : ContinuousConstSMul P (Total P) where
  continuous_const_smul g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => continuous_pi fun a => coordinate n (g⁻¹ * a)

abbrev Base (P : Type) [Group P] := Quotient (MulAction.orbitRel P (Total P))

def proj : C(Total P,Base P) :=
  ⟨Quotient.mk (MulAction.orbitRel P (Total P)),
    (isQuotientMap_quotient_mk' (s := MulAction.orbitRel P (Total P))).continuous⟩

theorem quotient_cover (P : Type) [Group P] : IsQuotientCoveringMap (proj (P := P)) P where
  toIsQuotientMap := isQuotientMap_quotient_mk' (s := MulAction.orbitRel P (Total P))
  apply_eq_iff_mem_orbit := Quotient.eq'' (s₁ := MulAction.orbitRel P (Total P))
  disjoint x := by
    obtain ⟨n,a,ha⟩ := x.property.2
    refine ⟨{y : Total P | y.val n a ≠ 0},
      (isOpen_ne_fun (coordinate n a) continuous_const).mem_nhds ha,?_⟩
    rintro g ⟨_,⟨y,hy,rfl⟩,hg⟩
    have h : g⁻¹ * a = a := y.property.1 n _ _ hg hy
    exact inv_eq_one.mp (mul_right_cancel (h.trans (one_mul a).symm))

theorem covering (P : Type) [Group P] : IsCoveringMap (proj (P := P)) :=
  (quotient_cover P).isCoveringMap

theorem proj_smul (g : P) (x : Total P) : proj (g • x) = proj x :=
  (quotient_cover P).map_smul g

theorem onto (P : Type) [Group P] : Function.Surjective (proj (P := P)) :=
  (quotient_cover P).surjective

instance pathConnected : PathConnectedSpace (Base P) :=
  (onto P).pathConnectedSpace proj.continuous

def group (x : Total P) : FundamentalGroup (Base P) (proj x) ≃* P :=
  ((quotient_cover P).fundamentalGroupEquiv ⟨x,rfl⟩).trans (MulEquiv.inv' P).symm

theorem group_lift (x : Total P) {p : Path (proj x) (proj x)} {g : P} {l : C(I,Total P)}
    (h : proj ∘ l = p) (h₀ : l 0 = x) (h₁ : l 1 = g • x) :
    group x (FundamentalGroup.fromPath ⟦p⟧) = g⁻¹ := by
  have he := (quotient_cover P).fundamentalGroupToMulOpposite_apply_mk_eq
    (e := ⟨x,rfl⟩) h h₀ h₁
  exact congrArg (MulEquiv.inv' P).symm he

end TwoLink.External.Milnor
