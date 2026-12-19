module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Finite presentation passes to finite extensions

We first prove that a surjection from a finitely generated group onto a
finitely presented group has finitely normally generated kernel. Apply
this fact to the preimage of a finite-index subgroup in a free group.
-/

@[expose] public section

namespace TwoLink.Algebra

open Subgroup

variable {A B : Type} [Group A] [Group B]

theorem finite_normal_kernel [hA : Group.FG A] [hB : Group.IsFinitelyPresented B]
    (f : A →* B) (hf : Function.Surjective f) : f.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨X,hX,finX⟩ := Group.fg_iff.mp hA
  obtain ⟨n,π,hπ,R,finR,hR⟩ := hB.out
  -- Lift the presentation generators, then choose words for the generators of A.
  choose y hy using fun i : Fin n => hf (π (FreeGroup.of i))
  let L := FreeGroup.lift y
  have hL : f.comp L = π := by
    apply FreeGroup.ext_hom
    intro i
    change f (FreeGroup.lift y (FreeGroup.of i)) = _
    rw [FreeGroup.lift_apply_of, hy]
  choose w hw using fun x : A => hπ (f x)
  let D (x : A) := x / L (w x)
  let S := L '' R ∪ D '' X
  let N := normalClosure S
  refine ⟨S, (finR.image _).union (finX.image _), le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ (⟨r,hr,rfl⟩ | ⟨x,_,rfl⟩)
    · have hr' : r ∈ π.ker := hR ▸ (show r ∈ normalClosure R from subset_normalClosure hr)
      exact (DFunLike.congr_fun hL r).trans (MonoidHom.mem_ker.mp hr')
    · change f (x / L (w x)) = 1
      rw [map_div, show f (L (w x)) = π (w x) from DFunLike.congr_fun hL _, hw]
      exact div_eq_one.mpr rfl
  · let q := QuotientGroup.mk' N
    have hk : π.ker ≤ (q.comp L).ker := by
      rw [← hR]
      apply normalClosure_le_normal
      intro r hr
      exact (QuotientGroup.eq_one_iff (L r)).mpr (subset_normalClosure
        (show L r ∈ S from Or.inl ⟨r,hr,rfl⟩))
    let e := QuotientGroup.liftEquiv π.ker hπ rfl
    let u := (QuotientGroup.lift π.ker (q.comp L) hk).comp e.symm.toMonoidHom
    have hu (r : FreeGroup (Fin n)) : u (π r) = q (L r) := by
      change QuotientGroup.lift π.ker (q.comp L) hk (e.symm (e (r : _ ⧸ π.ker))) = _
      rw [e.symm_apply_apply]
      rfl
    have he : q = u.comp f := by
      apply MonoidHom.eq_of_eqOn_dense hX
      intro x hx
      change q x = u (f x)
      rw [← hw x, hu]
      exact QuotientGroup.eq_iff_div_mem.mpr (subset_normalClosure
        (show D x ∈ S from Or.inr ⟨x,hx,rfl⟩))
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    change q x = 1
    rw [he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

/-- If a finite-index subgroup is finitely presented, so is the ambient
finitely generated group. The subgroup need not be normal. -/
theorem fp_of_finite_index [hB : Group.FG B] (W : Subgroup B)
    [hidx : W.FiniteIndex] [Group.IsFinitelyPresented W] : Group.IsFinitelyPresented B := by
  obtain ⟨α,_,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hB
  have : (W.comap f).FiniteIndex :=
    ⟨by rw [W.index_comap_of_surjective hf]; exact hidx.index_ne_zero⟩
  let g := f.subgroupComap W
  obtain ⟨R,hfin,hR⟩ := finite_normal_kernel g (f.subgroupComap_surjective W hf)
  let ι := (W.comap f).subtype
  apply Group.IsFinitelyPresented.of_surjective f hf
  refine ⟨ι '' R, hfin.image _, le_antisymm ?_ ?_⟩
  · apply normalClosure_le_normal
    rintro _ ⟨r,hr,rfl⟩
    have hk : r ∈ g.ker := hR ▸ (show r ∈ normalClosure R from subset_normalClosure hr)
    exact congrArg W.subtype (MonoidHom.mem_ker.mp hk)
  · intro x hx
    have hx' : x ∈ W.comap f := by
      change f x ∈ W
      rw [MonoidHom.mem_ker.mp hx]
      exact W.one_mem
    let z : W.comap f := ⟨x,hx'⟩
    have hz : z ∈ g.ker := MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx))
    exact (comap_normalClosure_image_ge R ι) (show z ∈ normalClosure R from hR.symm ▸ hz)

end TwoLink.Algebra
