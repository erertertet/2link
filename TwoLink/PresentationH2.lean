module

public import TwoLink.DetectH2
public import TwoLink.FreeHomology

/-!
# Vanishing of integral H₂ from a finite independent set of relators

We work directly with group homology. Pull any 2-cocycle back to the free
group, split it there, then correct the splitting by a character to make
it constant on fibers. The rational characters dual to the relators give
the correction because the chosen coefficients admit coherent roots.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Bar

variable {F W B : Type} [Group F] [Group W] [AddCommGroup B]

lemma descend (π : F →* W) (surj : Function.Surjective π)
    {C : Type} (r : C → F) (pres : Subgroup.normalClosure (Set.range r) = π.ker)
    (c : W → W → B) (b : F → B)
    (hb : ∀ x y, b x + b y = c (π x) (π y) + b (x*y)) (hr : ∀ i, b (r i) = b 1) :
    ∃ a : W → B, ∀ x y, a x + a y = c x y + a (x*y) := by
  have left (n x : F) (hn : π n = 1) (hn' : b n = b 1) : b (n*x) = b x := by
    have h := hb n x
    rw [hn', hn] at h
    have h' := hb 1 x
    rw [map_one, one_mul] at h'
    exact add_left_cancel (h.symm.trans h')
  have right (x n : F) (hn : π n = 1) (hn' : b n = b 1) : b (x*n) = b x := by
    have h := hb x n
    rw [hn', hn] at h
    have h' := hb x 1
    rw [map_one, mul_one] at h'
    exact add_left_cancel (h.symm.trans h')
  let T : Subgroup F := {
    carrier := {n | π n = 1 ∧ b n = b 1}
    one_mem' := ⟨map_one π, rfl⟩
    mul_mem' := fun {x y} hx hy =>
      ⟨by rw [map_mul, hx.1, hy.1, one_mul], (left x y hx.1 hx.2).trans hy.2⟩
    inv_mem' := fun {x} hx =>
      ⟨by rw [map_inv, hx.1, inv_one], by
        have h := left x x⁻¹ hx.1 hx.2
        rw [mul_inv_cancel] at h
        exact h.symm⟩
  }
  have : T.Normal := by
    constructor
    intro n hn g
    refine ⟨by rw [map_mul, map_mul, map_inv, hn.1, mul_one, mul_inv_cancel], ?_⟩
    have h := hb (g*n) g⁻¹
    rw [right g n hn.1 hn.2, map_mul, hn.1, mul_one] at h
    have h' := hb g g⁻¹
    rw [mul_inv_cancel] at h'
    exact add_left_cancel (h.symm.trans h')
  have hk : π.ker ≤ T := by
    rw [← pres]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact ⟨MonoidHom.mem_ker.mp (pres ▸ Subgroup.subset_normalClosure ⟨i,rfl⟩), hr i⟩
  have fiber (x y : F) (h : π x = π y) : b x = b y := by
    have hm : x * y⁻¹ ∈ T := hk (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel])
    simpa only [inv_mul_cancel_right] using left _ y hm.1 hm.2
  choose s hs using surj
  refine ⟨fun x => b (s x), fun x y => ?_⟩
  rw [hb, hs, hs, fiber (s x * s y) (s (x*y)) (by rw [map_mul, hs, hs, hs])]

/-- Prescribing arbitrary rational values on a finite family of words
also allows us to prescribe arbitrary values in a group with roots. -/
lemma correct {C : Type} [Finite C] (r : C → F)
    (dual : ∀ v : C → ℚ, ∃ f : F →* Multiplicative ℚ, ∀ i, (f (r i)).toAdd = v i)
    (hB : HasRoots B) (v : C → B) :
    ∃ f : F →* Multiplicative B, ∀ i, (f (r i)).toAdd = v i := by
  classical
  let _ := Fintype.ofFinite C
  choose d hd using fun i : C => dual (fun j => if j = i then 1 else 0)
  choose u hu using fun i => hB (v i)
  let g (i : C) := (u i).toMultiplicative.comp (d i)
  refine ⟨∏ i, g i, fun j => ?_⟩
  rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single j]
  · change u j ((d j (r j)).toAdd) = v j
    rw [hd, ite_eq_left rfl, hu]
  · intro i _ hij
    apply Multiplicative.toAdd.injective
    change u i ((d i (r j)).toAdd) = 0
    rw [hd, ite_eq_right (Ne.symm hij), map_zero]
  · simp

/-- The integral H₂ criterion for free presentations. -/
theorem h₂_of_independent_relators {C X : Type} [Finite C]
    (π : FreeGroup X →* W) (surj : Function.Surjective π)
    (r : C → FreeGroup X) (pres : Subgroup.normalClosure (Set.range r) = π.ker)
    (dual : ∀ v : C → ℚ, ∃ f : FreeGroup X →* Multiplicative ℚ, ∀ i, (f (r i)).toAdd = v i) :
    H2Zero W := by
  apply h₂_of_splittings
  intro B _ hB c hc
  have hfree : H2Zero (FreeGroup X) := free_homology (MulEquiv.refl _) ℤ 0
  have hbasis : AbelianBasis (@FreeGroup.of X) := by
    rw [AbelianBasis, FreeGroup.lift_of_eq_id, Group.Abelianization.map_id]
    exact Function.bijective_id
  obtain ⟨b,hb⟩ := coboundary hbasis hfree (fun x y => c (π x) (π y))
    (fun x y z => by rw [map_mul, map_mul]; exact hc _ _ _)
  obtain ⟨f,hf⟩ := correct r dual hB (fun i => b (r i) - b 1)
  apply descend π surj r pres c (fun x => b x - (f x).toAdd)
  · intro x y
    rw [map_mul, toAdd_mul, sub_add_sub_comm, hb, add_sub_assoc]
  · intro i
    rw [hf, map_one, toAdd_one, sub_zero, sub_sub_cancel]

end TwoLink.Algebra.Bar
