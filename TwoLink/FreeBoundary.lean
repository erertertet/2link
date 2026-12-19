module

public import TwoLink.FreeDerivative

/-!
# The augmentation sequence for a free quotient

For a group G acting on its free quotient Q by left multiplication, the
kernel of the augmentation of A[Q] is naturally the sum of copies of A[Q]
indexed by a basis of Q. The left inverse to the boundary need only be
linear. The boundary itself and augmentation are G-equivariant.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finsupp
namespace TwoLink.Algebra.FreeBoundary

variable {Q I : Type} [Group Q] (e : FreeGroup I ≃* Q)
  (A : Type) [AddCommGroup A]

def edge (x : Q) : (I →₀ A) →ₗ[ℤ] (Q →₀ A) :=
  lsum ℤ fun i => lsingle (x * e (FreeGroup.of i)) - lsingle x

def dLin : (Q →₀ I →₀ A) →ₗ[ℤ] (Q →₀ A) := lsum ℤ (edge e A)

lemma d_single (x : Q) (i : I) (a : A) :
    dLin e A (single x (single i a)) = single (x * e (FreeGroup.of i)) a - single x a := by
  rw [dLin, lsum_single, edge, lsum_single]
  rfl

abbrev reg := (Orbit.regular Q).permutation (I →₀ A)

def integrate : (Q →₀ A) →ₗ[ℤ] (Q →₀ I →₀ A) :=
  lsum ℤ (FreeDerivative.deriv (reg (Q := Q) (I := I) A) e fun i => lsingle 1 ∘ₗ lsingle i)

lemma integrate_d (x : Q) (i : I) (a : A) :
    integrate e A (dLin e A (single x (single i a))) = single x (single i a) := by
  rw [d_single, map_sub, integrate, lsum_single, lsum_single, FreeDerivative.deriv_mul,
    FreeDerivative.deriv_of, LinearMap.add_apply, add_sub_cancel_left]
  change (Orbit.regular Q).permutation (I →₀ A) x (single 1 (single i a)) = _
  rw [Orbit.perm_single]
  exact congrArg (fun y : Q => single y (single i a)) (mul_one x)

lemma d_injective : Function.Injective (dLin e A) := by
  have h : integrate e A ∘ₗ dLin e A = LinearMap.id := by
    apply lhom_ext'
    intro x
    apply lhom_ext
    intro i a
    exact integrate_d e A x i a
  exact Function.LeftInverse.injective (g := integrate e A) (fun v => DFunLike.congr_fun h v)

lemma aug_d : Orbit.augLin A ∘ₗ dLin e A = 0 := by
  apply lhom_ext'
  intro x
  apply lhom_ext
  intro i a
  change Orbit.augLin A (dLin e A (single x (single i a))) = 0
  rw [d_single, map_sub, Orbit.aug_single, Orbit.aug_single, sub_self]

lemma differences (w : FreeGroup I) (a : A) (x : Q) :
    single (x * e w) a - single x a ∈ LinearMap.range (dLin e A) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => exact ⟨single x (single i a), d_single e A x i a⟩
  | inv_of i ih =>
    have h := (LinearMap.range (dLin e A)).neg_mem (ih (x * e (FreeGroup.of i)⁻¹))
    rw [map_inv, inv_mul_cancel_right, neg_sub] at h
    rw [map_inv]
    exact h
  | mul u v ihu ihv =>
    rw [map_mul, ← mul_assoc]
    simpa only [sub_add_sub_cancel] using
      (LinearMap.range (dLin e A)).add_mem (ihv (x * e u)) (ihu x)

lemma subtract_aug (v : Q →₀ A) :
    v - single 1 (Orbit.augLin A v) ∈ LinearMap.range (dLin e A) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | single x a =>
    obtain ⟨w,rfl⟩ := e.surjective x
    rw [Orbit.aug_single]
    simpa only [one_mul] using differences e A w a 1
  | add x y hx hy =>
    rw [map_add, single_add, add_sub_add_comm]
    exact (LinearMap.range _).add_mem hx hy

theorem range_ker : LinearMap.range (dLin e A) = LinearMap.ker (Orbit.augLin A) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr (aug_d e A)) ?_
  intro v hv
  have h := subtract_aug e A v
  rw [LinearMap.mem_ker.mp hv, single_zero, sub_zero] at h
  exact h

variable {G : Type} [Group G] (f : G →* Q) (hf : Function.Surjective f)

def boundary : (Orbit.ofQuot f hf).moduleRep (I →₀ A) ⟶ (Orbit.ofQuot f hf).moduleRep A :=
  Rep.ofHom ⟨dLin e A, fun g => by
    apply lhom_ext'
    intro x
    apply lhom_ext
    intro i a
    let o := Orbit.ofQuot f hf
    change dLin e A (o.permutation (I →₀ A) g (single x (single i a))) =
      o.permutation A g (dLin e A (single x (single i a)))
    rw [Orbit.perm_single, d_single, d_single, map_sub, Orbit.perm_single, Orbit.perm_single]
    simp only [o, Orbit.ofQuot, mul_assoc]⟩

def seq : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (boundary e A f hf) ((Orbit.ofQuot f hf).aug A) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun (aug_d e A) v)

theorem shortExact : (seq e A f hf).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep ℤ G) (ModuleCat ℤ)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact range_ker e A
  · exact (Rep.mono_iff_injective _).mpr (d_injective e A)
  · apply (Rep.epi_iff_surjective _).mpr
    intro a
    exact ⟨single (1 : Q) a, Orbit.aug_single A _ _⟩

end TwoLink.Algebra.FreeBoundary
