module

public import TwoLink.Covers
public import TwoLink.ParafreeProof.Resolution
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Inducing integral representations along a subgroup

The coset direct sum model works with no index bound and no finiteness
hypothesis on the free kernel. We check exactness on each coordinate and
lift through epimorphisms by evaluation at the base point.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Finsupp

namespace TwoLink.Algebra.Orbit

variable {G X : Type} [Group G] {S : Subgroup G} (o : Orbit S X)

def sectionElt (x : X) := (o.hit x).choose * (o.hit o.base).choose⁻¹

@[simp] lemma section_base : o.sectionElt o.base = 1 := mul_inv_cancel _

lemma section_hit (x : X) : o.act (o.sectionElt x) o.base = x := by
  have he := (o.hit o.base).choose_spec
  have hi : o.act (o.hit o.base).choose⁻¹ o.base = o.base := by
    calc
      _ = o.act (o.hit o.base).choose⁻¹ (o.act (o.hit o.base).choose o.base) :=
        congrArg _ he.symm
      _ = _ := by rw [← o.mul,inv_mul_cancel,o.one]
  rw [sectionElt,o.mul,hi]
  exact (o.hit x).choose_spec

def step (g : G) (x : X) : S :=
  ⟨(o.sectionElt (o.act g x))⁻¹ * g * o.sectionElt x,by
    apply (o.stab _).mp
    rw [o.mul,o.section_hit,o.mul]
    calc
      _ = o.act (o.sectionElt (o.act g x))⁻¹
          (o.act (o.sectionElt (o.act g x)) o.base) := congrArg _ (o.section_hit _).symm
      _ = _ := by rw [← o.mul,inv_mul_cancel,o.one]⟩

@[simp] lemma step_one (x : X) : o.step 1 x = 1 := by
  apply Subtype.ext
  simp [step,o.one]

lemma step_mul (g h : G) (x : X) : o.step (g*h) x = o.step g (o.act h x) * o.step h x := by
  apply Subtype.ext
  simp only [step,o.mul,Subgroup.coe_mul]
  group

lemma step_base (s : S) : o.step s o.base = s := by
  apply Subtype.ext
  simp [step,(o.stab _).mpr s.property]

lemma step_rep (x : X) : o.step (o.sectionElt x) o.base = 1 := by
  apply Subtype.ext
  simp [step,o.section_hit]

variable {R : Type} [CommRing R] (M : Rep.{0} R S)

def linearAction (g : G) : (X →₀ M) →ₗ[R] (X →₀ M) :=
  lsum R fun x => lsingle (o.act g x) ∘ₗ M.ρ (o.step g x)

lemma linear_single (g : G) (x : X) (m : M) :
    o.linearAction M g (single x m) = single (o.act g x) (M.ρ (o.step g x) m) := by
  simp [linearAction]

def twisted : Representation R G (X →₀ M) where
  toFun := o.linearAction M
  map_one' := by
    apply lhom_ext
    intro x m
    rw [linear_single,o.one,step_one,map_one]
    rfl
  map_mul' g h := by
    apply lhom_ext
    intro x m
    change o.linearAction M (g*h) _ = o.linearAction M g (o.linearAction M h _)
    rw [linear_single,linear_single,linear_single,o.mul,o.step_mul,map_mul]
    rfl

abbrev induce := Rep.of (o.twisted M)

lemma induced_single (g : G) (x : X) (m : M) :
    (o.induce M).ρ g (single x m) = single (o.act g x) (M.ρ (o.step g x) m) :=
  o.linear_single _ _ _ _

theorem induce_trivial (A : Type) [AddCommGroup A] :
    o.induce (Rep.trivial ℤ S A) = o.moduleRep A := by
  have he : o.twisted (Rep.trivial ℤ S A) = o.permutation A := by
    apply MonoidHom.ext
    intro g
    apply lhom_ext
    intro x a
    rw [o.perm_single]
    exact o.linear_single _ _ _ _
  exact congrArg Rep.of he

variable {M} {N : Rep.{0} R S}

def imap (f : M ⟶ N) : o.induce M ⟶ o.induce N :=
  Rep.ofHom ⟨mapRange.linearMap f.hom.toLinearMap,fun g => by
    apply lhom_ext
    intro x m
    change mapRange f.hom (map_zero _) ((o.induce M).ρ g (single x m)) =
      (o.induce N).ρ g (mapRange f.hom (map_zero _) (single x m))
    rw [induced_single,mapRange_single,mapRange_single,induced_single,Rep.hom_comm_apply]⟩

variable (C : ShortComplex (Rep.{0} R S))

def inducedSeq : ShortComplex (Rep R G) :=
  ShortComplex.mk (o.imap C.f) (o.imap C.g) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply lhom_ext
    intro x m
    change mapRange C.g.hom (map_zero _) (mapRange C.f.hom (map_zero _) (single x m)) = 0
    have he : C.g.hom (C.f.hom m) = 0 := congrArg (fun f => f.hom m) C.zero
    rw [mapRange_single,mapRange_single,he,single_zero])

lemma induce_exact (h : C.ShortExact) : (o.inducedSeq C).ShortExact := by
  have inj := (Rep.mono_iff_injective _).mp h.mono_f
  have sur := (Rep.epi_iff_surjective _).mp h.epi_g
  apply ShortComplex.ShortExact.mk'
  · have he := h.exact
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep R S) (ModuleCat R)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker] at he
    change LinearMap.range C.f.hom.toLinearMap = LinearMap.ker C.g.hom.toLinearMap at he
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep R G) (ModuleCat R)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (mapRange.linearMap (α := X) C.f.hom.toLinearMap) =
      LinearMap.ker (mapRange.linearMap C.g.hom.toLinearMap)
    rw [range_mapRange_linearMap _ (LinearMap.ker_eq_bot.mpr inj),ker_mapRange,he]
  · exact (Rep.mono_iff_injective _).mpr (mapRange_injective _ (map_zero _) inj)
  · exact (Rep.epi_iff_surjective _).mpr (mapRange_surjective _ (map_zero _) sur)

variable {B E : Rep.{0} R G}

def unitPart (a : o.induce M ⟶ B) : M ⟶ Rep.res S.subtype B :=
  Rep.ofHom ⟨a.hom.toLinearMap ∘ₗ lsingle o.base,fun s => by
    apply LinearMap.ext
    intro m
    change a.hom (single o.base (M.ρ s m)) = B.ρ (s : G) (a.hom (single o.base m))
    rw [← Rep.hom_comm_apply,induced_single,step_base,(o.stab _).mpr s.property]⟩

def extendPart (b : M ⟶ Rep.res S.subtype E) : o.induce M ⟶ E :=
  Rep.ofHom ⟨lsum R fun x => E.ρ (o.sectionElt x) ∘ₗ b.hom.toLinearMap,fun g => by
    apply lhom_ext
    intro x m
    let U : (X →₀ M) →ₗ[R] E := lsum R fun x => E.ρ (o.sectionElt x) ∘ₗ b.hom.toLinearMap
    have hu (x : X) (m : M) : U (single x m) = E.ρ (o.sectionElt x) (b.hom m) := by
      simp [U]
    change U ((o.induce M).ρ g (single x m)) = E.ρ g (U (single x m))
    rw [induced_single,hu,hu,Rep.hom_comm_apply]
    change E.ρ _ (E.ρ (o.step g x : G) _) = _
    have he : o.sectionElt (o.act g x) * (o.step g x : G) = g * o.sectionElt x := by
      simp [step,mul_assoc]
    rw [← mul_apply_eq_comp,← map_mul,he,map_mul]
    rfl⟩

lemma extendPart_single (b : M ⟶ Rep.res S.subtype E) (x : X) (m : M) :
    (o.extendPart (E := E) b).hom (single x m) = E.ρ (o.sectionElt x) (b.hom m) := by
  change (lsum R fun x => E.ρ (o.sectionElt x) ∘ₗ b.hom.toLinearMap) (single x m) = _
  simp

theorem induce_projective (M : Rep.{0} R S) [Projective M] : Projective (o.induce M) := by
  constructor
  intro E B a f hf
  have : Epi (Rep.resMap S.subtype f) := (Rep.epi_iff_surjective _).mpr
    ((Rep.epi_iff_surjective f).mp hf)
  obtain ⟨b,hb⟩ := Projective.factors (o.unitPart a) (Rep.resMap S.subtype f)
  refine ⟨o.extendPart (E := E) b,?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply lhom_ext
  intro x m
  have e : f.hom (b.hom m) = a.hom (single o.base m) := congrArg (fun w => w.hom m) hb
  change f.hom ((o.extendPart (E := E) b).hom (single x m)) = a.hom (single x m)
  rw [extendPart_single,Rep.hom_comm_apply,e,← Rep.hom_comm_apply,induced_single,step_rep,
    section_hit,map_one]
  rfl

/-- Induction preserves each finite projective-dimension bound. -/
theorem induce_pd (M : Rep.{0} R S) {n : ℕ} (h : HasProjectiveDimensionLE M n) :
    HasProjectiveDimensionLE (o.induce M) n := by
  rw [← ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE] at h
  induction h with
  | zero M hM =>
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp (@induce_projective _ _ _ _ o _ _ M hM)
  | succ C n hC h₂ _ ih =>
    apply ((o.induce_exact C hC).hasProjectiveDimensionLT_X₃_iff n ?_).mpr ih
    exact @induce_projective _ _ _ _ o _ _ C.X₂ h₂

theorem moduleRep_pd (A : Type) [AddCommGroup A] {n : ℕ}
    (h : HasProjectiveDimensionLE (Rep.trivial ℤ S A) n) :
    HasProjectiveDimensionLE (o.moduleRep A) n := by
  rw [← o.induce_trivial]
  exact o.induce_pd _ h

end TwoLink.Algebra.Orbit
