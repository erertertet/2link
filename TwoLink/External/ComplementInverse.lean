module

public import TwoLink.External.ComplementFrame
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The inverse function theorem in normal coordinates

In a local orthonormal frame the derivative at the zero section separates
into a tangential term and a normal term. This gives a local open embedding
of a product of two balls by the ordinary inverse function theorem.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Frame

open scoped ContDiff Topology RealInnerProductSpace

variable {f : E 2 → E 4} {b : Fin 2 → E 4} {x : E 2}

def offset (f : E 2 → E 4) (b : Fin 2 → E 4) (p : E 2 × E 2) : E 4 :=
  f p.1 + normalMap f b p

@[simp] theorem offset_zero (f : E 2 → E 4) (b : Fin 2 → E 4) (x : E 2) :
    offset f b (x,0) = f x := by simp [offset,normalMap]

theorem offset_smooth (hf : ContDiffAt ℝ 2 f x)
    (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) :
    ContDiffAt ℝ 1 (offset f b) (x,0) :=
  ((hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).comp (x,0) (f := Prod.fst) contDiffAt_fst).add
    (normalMap_smooth hf h 0)

theorem derivative_offset (hf : ContDiffAt ℝ 2 f x)
    (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) (u v : E 2) :
    fderiv ℝ (offset f b) (x,0) (u,v) = fderiv ℝ f x u + frame h v := by
  let D := fderiv ℝ (offset f b) (x,0)
  have hd : HasFDerivAt (offset f b) D (x,0) :=
    ((offset_smooth hf h).differentiableAt one_ne_zero).hasFDerivAt
  have ha : D (u,0) = fderiv ℝ f x u := by
    let i := ContinuousLinearMap.inl ℝ (E 2) (E 2)
    have h₁ : HasFDerivAt (offset f b ∘ i) (D.comp i) x := hd.comp x i.hasFDerivAt
    rw [show offset f b ∘ i = f from funext (offset_zero f b)] at h₁
    exact congrArg (fun D' : E 2 →L[ℝ] E 4 => D' u) h₁.fderiv.symm
  have hb : D (0,v) = frame h v := by
    let j (y : E 2) := (x,y)
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ (E 2) (E 2)) 0 :=
      (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
    have h₂ : HasFDerivAt (offset f b ∘ j)
        (D.comp (ContinuousLinearMap.inr ℝ (E 2) (E 2))) 0 := hd.comp 0 hj
    have h₃ : HasFDerivAt (offset f b ∘ j) (frame h).toContinuousLinearMap 0 :=
      (frame h).toContinuousLinearMap.hasFDerivAt.const_add (f x)
    exact congrArg (fun D' : E 2 →L[ℝ] E 4 => D' v) (h₂.unique h₃)
  simpa only [Prod.mk_add_mk,add_zero,zero_add,ha,hb] using D.map_add (u,0) (0,v)

theorem derivative_injective (hf : ContDiffAt ℝ 2 f x)
    (hi : Function.Injective (fderiv ℝ f x))
    (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) :
    Function.Injective (fderiv ℝ (offset f b) (x,0)) := by
  intro p q he
  obtain ⟨u,v⟩ := p
  obtain ⟨u',v'⟩ := q
  rw [derivative_offset hf h,derivative_offset hf h] at he
  have he' : fderiv ℝ f x (u-u') = frame h (v'-v) := by
    rw [map_sub,map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have hz : fderiv ℝ f x (u-u') = 0 := by
    let K := LinearMap.range (fderiv ℝ f x).toLinearMap
    have h₁ : fderiv ℝ f x (u-u') ∈ K := ⟨_,rfl⟩
    have h₂ : fderiv ℝ f x (u-u') ∈ Kᗮ := by
      rw [he',← frame_range hi h]
      exact ⟨_,rfl⟩
    exact Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint _ h₁ h₂
  have hu : u = u' := sub_eq_zero.mp (hi (hz.trans (map_zero _).symm))
  subst u'
  exact Prod.ext rfl ((frame h).injective (add_left_cancel he))

theorem offset_chart (hf : ContDiffAt ℝ 2 f x)
    (hi : Function.Injective (fderiv ℝ f x))
    (h : LinearIndependent ℝ (columns (fderiv ℝ f x) b)) :
    ∃ e : OpenPartialHomeomorph (E 2 × E 2) (E 4),
      (x,0) ∈ e.source ∧ (e : E 2 × E 2 → E 4) = offset f b := by
  let D := fderiv ℝ (offset f b) (x,0)
  have hi' : Function.Injective D.toLinearMap := derivative_injective hf hi h
  have hs : Function.Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin])).mp hi'
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi')
    (LinearMap.range_eq_top.mpr hs)
  have hd := offset_smooth hf h
  have he : HasFDerivAt (offset f b) e.toContinuousLinearMap (x,0) :=
    (hd.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hd.toOpenPartialHomeomorph _ he one_ne_zero,
    hd.mem_toOpenPartialHomeomorph_source he one_ne_zero,rfl⟩

end TwoLink.External.Frame
