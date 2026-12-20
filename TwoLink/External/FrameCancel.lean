module

public import TwoLink.External.FrameRotate

/-!
# Smooth cancellation over a sphere of dimension at most two

Given a smoothly varying injection into a bundle of rank larger
by the normal rank of the sphere in dimension five,
rotate the last field to a fixed axis and pass to the quotient by it.
The remaining columns are still independent. Repeating this procedure
gives smooth columns completing the given injection to a basis.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Polar

variable {m : ℕ}

variable {D F H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma postcomp {a : Sphere m → D →L[ℝ] F} (ha : Smooth a) (b : F →L[ℝ] H) :
    Smooth (fun x => b.comp (a x)) := by
  have hb : Smooth (fun _ : Sphere m => b) := contMDiff_const
  exact hb.clm_comp ha

lemma precomp {a : Sphere m → F →L[ℝ] H} (ha : Smooth a) (b : D →L[ℝ] F) :
    Smooth (fun x => (a x).comp b) := by
  have hb : Smooth (fun _ : Sphere m => b) := contMDiff_const
  exact ha.clm_comp hb

/-- An injection with a smooth complement of the required rank. -/
def Complement (a : Sphere m → D →L[ℝ] F) : Prop :=
  ∃ c : Sphere m → E (5-m) →L[ℝ] F, Smooth c ∧
    ∀ x z u, a x z + c x u = 0 → z = 0 ∧ u = 0

lemma complement_transport {D' F' : Type} [NormedAddCommGroup D'] [NormedSpace ℝ D']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : Sphere m → D →L[ℝ] F}
    (d : D' ≃L[ℝ] D) (e : Sphere m → F ≃L[ℝ] F')
    (he : Smooth (fun x => (e x).symm.toContinuousLinearMap))
    (h : Complement (fun x => (e x).toContinuousLinearMap.comp
      ((a x).comp d.toContinuousLinearMap))) : Complement a := by
  obtain ⟨c,hc,hi⟩ := h
  refine ⟨fun x => (e x).symm.toContinuousLinearMap.comp (c x),he.clm_comp hc,?_⟩
  intro x z u hzu
  change a x z + (e x).symm (c x u) = 0 at hzu
  have hh := congrArg (e x) hzu
  rw [map_add,(e x).apply_symm_apply,map_zero] at hh
  have hx : (e x) (a x (d (d.symm z))) + c x u = 0 := by rw [d.apply_symm_apply,hh]
  obtain ⟨hz,hu⟩ := hi x _ u hx
  exact ⟨d.symm.injective (hz.trans (map_zero _).symm),hu⟩

namespace Cancel

lemma project {a : Sphere m → (D × ℝ) →L[ℝ] (F × ℝ)}
    (ha : Smooth a) (hi : ∀ x, Injective (a x)) {r : Sphere m → ℝ} (hr : ∀ x, r x ≠ 0)
    (he : ∀ x t, a x (0,t) = (0,t * r x)) :
    ∃ b : Sphere m → D →L[ℝ] F, Smooth b ∧ (∀ x, Injective (b x)) ∧
      ∀ x z, (a x z).1 = b x z.1 := by
  let b (x) := (ContinuousLinearMap.fst ℝ F ℝ).comp
    ((a x).comp (ContinuousLinearMap.inl ℝ D ℝ))
  refine ⟨b,postcomp (precomp ha _) _,?_,?_⟩
  · intro x
    rw [injective_iff_map_eq_zero]
    intro z hz
    change (a x (z,0)).1 = 0 at hz
    have hh : a x (z,0) = a x (0,(a x (z,0)).2 / r x) := by
      rw [he,div_mul_cancel₀ _ (hr x)]
      exact Prod.ext hz rfl
    exact congrArg Prod.fst (hi x hh)
  · rintro x ⟨z,t⟩
    change (a x (z,t)).1 = (a x (z,0)).1
    rw [show (z,t) = (z,(0:ℝ)) + (0,t) by simp, map_add,he]
    simp

lemma lift {a : Sphere m → (D × ℝ) →L[ℝ] (F × ℝ)} (hi : ∀ x, Injective (a x))
    {b : Sphere m → D →L[ℝ] F} (he : ∀ x z, (a x z).1 = b x z.1)
    (h : Complement b) : Complement a := by
  obtain ⟨c,hc,hc'⟩ := h
  let d (x) := (ContinuousLinearMap.inl ℝ F ℝ).comp (c x)
  refine ⟨d,postcomp hc _,?_⟩
  intro x z u hzu
  have hh : (a x z).1 + c x u = 0 := congrArg Prod.fst hzu
  rw [he] at hh
  have hu := (hc' x _ _ hh).2
  rw [hu,map_zero,add_zero] at hzu
  exact ⟨hi x (hzu.trans (map_zero _).symm),hu⟩

end Cancel


theorem complete_columns (n : ℕ) {a : Sphere m → E n →L[ℝ] E ((5-m)+n)}
    (ha : Smooth a) (hi : ∀ x, Injective (a x))
    (hdim : m ≤ 2 := by decide) : Complement a := by
  induction n with
  | zero =>
    refine ⟨fun _ => ContinuousLinearMap.id ℝ (E (5-m)),contMDiff_const,?_⟩
    intro x z u h
    have hz : z = 0 := Subsingleton.elim _ _
    rw [hz,map_zero] at h
    exact ⟨hz,(zero_add u).symm.trans h⟩
  | succ n ih =>
    let v (x : Sphere m) := a x (axis n)
    have hv : Smooth v := ha.clm_apply (contMDiff_const (c := axis n))
    have hn (x : Sphere m) : v x ≠ 0 := by
      intro h
      have he := hi x (h.trans (map_zero (a x)).symm)
      have hu := axis_unit n
      rw [he,norm_zero] at hu
      exact zero_ne_one hu
    obtain ⟨Q,hQ,hQ',hQv⟩ :=
      straighten (n := (5-m)+n) (v := v) (by omega) hv hn
    let e (x : Sphere m) := (Q x).trans (stack ((5-m)+n)).symm
    have he : Smooth (fun x => (e x).toContinuousLinearMap) :=
      postcomp hQ (stack _).symm.toContinuousLinearMap
    have he' : Smooth (fun x => (e x).symm.toContinuousLinearMap) :=
      precomp hQ' (stack _).toContinuousLinearMap
    apply complement_transport (stack n) e he'
    let b (x : Sphere m) := (e x).toContinuousLinearMap.comp
      ((a x).comp (stack n).toContinuousLinearMap)
    have hb : Smooth b := he.clm_comp (precomp ha (stack n).toContinuousLinearMap)
    have hb' (x) : Injective (b x) :=
      (e x).injective.comp ((hi x).comp (stack n).injective)
    have heq (x : Sphere m) (t : ℝ) : b x (0,t) = (0,t * ‖v x‖) := by
      change (stack ((5-m)+n)).symm (Q x (a x (stack n (0,t)))) = _
      have h : stack n (0,t) = t • axis n := by
        rw [axis,← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
      rw [h,map_smul,map_smul,show a x (axis n) = v x from rfl,hQv,
        axis,smul_smul,map_smul,(stack ((5-m)+n)).symm_apply_apply,
        Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
    obtain ⟨c,hc,hc',hec⟩ := Cancel.project (r := fun x => ‖v x‖) hb hb'
      (fun x => norm_ne_zero_iff.mpr (hn x)) heq
    exact Cancel.lift hb' hec (ih hc hc')

/-- Smooth linear independence in a trivial bundle over a sphere with
quotient of the normal rank gives a smooth frame for that quotient. -/
theorem complete_frame [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ F = Module.finrank ℝ D + (5-m)) {a : Sphere m → D →L[ℝ] F}
    (ha : Smooth a) (hi : ∀ x, Injective (a x))
    (hdim : m ≤ 2 := by decide) : Complement a := by
  let n := Module.finrank ℝ D
  let d : E n ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let e : F ≃L[ℝ] E ((5-m)+n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin,hd,add_comm])
  apply complement_transport d (fun _ => e) contMDiff_const
  exact complete_columns n (postcomp (precomp ha _) _)
    (fun x => e.injective.comp ((hi x).comp d.injective)) hdim

end TwoLink.External.FrameTube
