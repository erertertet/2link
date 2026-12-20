module

public import TwoLink.External.SingularSmall
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Testing surjectivity of inclusion in integral degree two

Embed the cokernel in an injective abelian group. Its universal
functional on cycles extends to singular chains. If it kills the
homology of a subspace, subtract a coboundary so that the resulting
cocycle vanishes there on all triangles.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular CategoryTheory Topology Set

variable {X Y Z A B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [AddCommGroup A] [AddCommGroup B] {n : ℕ}
variable {f : C(X,Y)} {U : Set Y} {J : ModuleCat.{0} ℤ}

theorem lift_map (hf : IsEmbedding f) (g : C(Z,Y)) (h : range g ⊆ range f) :
    ∃ u : C(Z,X), f.comp u = g := by
  choose u hu using fun z => h (mem_range_self z)
  have he : f ∘ u = g := funext hu
  exact ⟨⟨u,hf.continuous_iff.mpr (by rw [he]; exact g.continuous)⟩,ContinuousMap.ext hu⟩

theorem extend_simplex (hf : Function.Injective f) (b : Simplex n X → A) :
    ∃ t : Simplex n Y → A, ∀ σ, t (f.comp σ) = b σ := by
  let g (σ : Simplex n X) := f.comp σ
  have hi : Function.Injective g := fun _ _ h =>
    ContinuousMap.ext fun z => hf (DFunLike.congr_fun h z)
  exact ⟨Function.extend g b 0,hi.extend_apply _ _⟩

theorem extend [Injective J] (i : A →+ B) (hi : Function.Injective i) (q : A →+ J) :
    ∃ g : B →+ J, ∀ x, g (i x) = q x := by
  let j := ModuleCat.ofHom i.toIntLinearMap
  let r : ModuleCat.of ℤ A ⟶ J := ModuleCat.ofHom
    ⟨q.toAddHom,fun n x => by
      have h := map_zsmul q n x
      have k := Int.cast_smul_eq_zsmul ℤ n (q x)
      rw [Int.cast_id] at k
      exact h.trans k.symm⟩
  have : Mono j := (ModuleCat.mono_iff_injective j).mpr hi
  refine ⟨(Injective.factorThru r j).hom.toAddMonoidHom,fun x => ?_⟩
  exact congrArg (fun w : ModuleCat.of ℤ A ⟶ J => w.hom x) (Injective.comp_factorThru r j)

theorem factor [Injective J] (i : A →+ B) (q : A →+ J) (h : ∀ x, i x = 0 → q x = 0) :
    ∃ g : B →+ J, ∀ x, g (i x) = q x := by
  let t := i.rangeRestrict
  have ht : t.ker ≤ q.ker := by
    intro x hx
    exact h x (congrArg Subtype.val (show t x = 0 from hx))
  let r := t.liftOfSurjective i.rangeRestrict_surjective ⟨q,ht⟩
  obtain ⟨g,hg⟩ := extend i.range.subtype Subtype.val_injective r
  refine ⟨g,fun x => (hg (t x)).trans ?_⟩
  simp [r]

/-- Singular two-cocycles, written as additive functions on chains. -/
def Closed (c : Chain 2 Y →+ A) : Prop := ∀ w, c (d 2 w) = 0

def Vanish (c : Chain 2 Y →+ A) (U : Set Y) : Prop :=
  ∀ σ : Simplex 2 Y, range σ ⊆ U → c (single σ) = 0

def δ (b : Simplex 1 Y → A) (σ : Simplex 2 Y) : A :=
  b (face σ 0) - b (face σ 1) + b (face σ 2)

def Primitive (c : Chain 2 Y →+ A) (U : Set Y) (b : Simplex 1 Y → A) : Prop :=
  ∀ σ : Simplex 2 Y, range σ ⊆ U → c (single σ) = δ b σ

def Relative (c : Chain 2 Y →+ A) (O U : Set Y) : Prop :=
  ∃ b, Primitive c U b ∧ ∀ e : Simplex 1 Y, range e ⊆ U ∩ O → b e = 0

theorem δ_eq (b : Simplex 1 Y → A) (σ : Simplex 2 Y) :
    δ b σ = lift b (d 1 (single σ)) := by
  simp [δ,d_triangle]

def adjust (c : Chain 2 Y →+ A) (b : Simplex 1 Y → A) : Chain 2 Y →+ A :=
  c - (lift b).comp (d 1)

theorem adjust_triangle (c : Chain 2 Y →+ A) (b : Simplex 1 Y → A) (σ : Simplex 2 Y) :
    adjust c b (single σ) = c (single σ) - δ b σ := by rw [δ_eq]; rfl

theorem adjust_cycle (c : Chain 2 Y →+ A) (b : Simplex 1 Y → A) (x : Cycles 1 Y) :
    adjust c b x.val = c x.val := by
  rw [adjust,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,cycle_d,map_zero,sub_zero]

theorem Closed.adjusted {c : Chain 2 Y →+ A} (hc : Closed c) (b : Simplex 1 Y → A) :
    Closed (adjust c b) := by
  intro w
  rw [adjust,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,hc,d_d,map_zero,sub_zero]

theorem primitive_range [Injective J] (hf : IsEmbedding f) (c : Chain 2 Y →+ J)
    (h : ∀ x : Cycles 1 X, c (push 2 f x.val) = 0) : ∃ b, Primitive c (range f) b := by
  obtain ⟨g,hg⟩ := factor (d 1) (c.comp (push 2 f)) (fun x hx => h ⟨x,hx⟩)
  obtain ⟨b,hb⟩ := extend_simplex hf.injective (fun e => g (single e))
  refine ⟨b,fun σ hσ => ?_⟩
  obtain ⟨τ,rfl⟩ := lift_map hf σ hσ
  rw [← push_single,δ]
  change (c.comp (push 2 f)) (single τ) =
    b (f.comp (face τ 0)) - b (f.comp (face τ 1)) + b (f.comp (face τ 2))
  rw [hb,hb,hb,← hg,d_triangle,map_add,map_sub]

theorem primitive_contractible [Injective J] (hf : IsEmbedding f) (c : Chain 2 Y →+ J)
    (hc : Closed c) (h : Subsingleton (Ambient.H₂ X)) : ∃ b, Primitive c (range f) b := by
  apply primitive_range hf
  intro x
  obtain ⟨w,hw⟩ := (class_zero_iff x).mp (h.elim _ _)
  rw [← hw,← d_push,hc]

/-- It suffices to test relative singular cocycles with injective
coefficients. -/
theorem detect (hf : IsEmbedding f)
    (h : ∀ (J : ModuleCat.{0} ℤ) [Injective J] (c : Chain 2 Y →+ J), Closed c →
      Vanish c (range f) → ∀ x : Cycles 1 Y, c x.val = 0) :
    Function.Surjective (Ambient.push 2 f) := by
  let R := (Ambient.push 2 f).range
  let q := QuotientAddGroup.mk' R
  let M := ModuleCat.of ℤ (Ambient.H₂ Y ⧸ R)
  let J := Injective.under M
  let j : (Ambient.H₂ Y ⧸ R) →+ J := (Injective.ι M).hom.toAddMonoidHom
  have hj : Function.Injective j := (ModuleCat.mono_iff_injective (Injective.ι M)).mp inferInstance
  obtain ⟨c,hc⟩ := extend (Cycles 1 Y).subtype Subtype.val_injective
    ((j.comp q).comp (classOf 1))
  have he (x : Cycles 1 Y) : c x.val = j (q (classOf 1 x)) := hc x
  have hcl : Closed c := by
    intro w
    change c (boundary 1 w).val = 0
    rw [he,class_boundary,map_zero,map_zero]
  have hv (x : Cycles 1 X) : c (push 2 f x.val) = 0 := by
    rw [← pushCycles_val,he,← push_classOf]
    rw [show q (Ambient.push 2 f (classOf 1 x)) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩,map_zero]
  obtain ⟨b,hb⟩ := primitive_range hf c hv
  have hz : Vanish (adjust c b) (range f) := by
    intro σ hσ
    rw [adjust_triangle,hb σ hσ,sub_self]
  intro z
  obtain ⟨x,rfl⟩ := classOf_surjective 1 z
  have hx := h J (adjust c b) (hcl.adjusted b) hz x
  rw [adjust_cycle,he,← map_zero j] at hx
  exact (QuotientAddGroup.eq_zero_iff _).mp (hj hx)

end TwoLink.External.Thom
