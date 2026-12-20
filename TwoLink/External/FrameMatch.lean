module

public import TwoLink.External.FrameDisk

/-!
# Choosing a disk-compatible normal framing around a circle

Given a moving basis split into fixed and normal columns, change only
the four normal columns so the resulting loop of bases extends across
a disk. This produces an actual smooth extension and does not require
a computation of the fundamental group of the rotation group.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Match

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Polar Disk

abbrev Circle := Sphere 1
abbrev Normal := E 4

variable {D F D' F' : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D'] [NormedSpace ℝ D'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

lemma invertible [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ D = Module.finrank ℝ F)
    {L : D →L[ℝ] F} (hi : Injective L) : L.IsInvertible := by
  have hs : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hd).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

/-- A normal coordinate change making the entire collection of columns
extend as a smooth independent family. -/
def Fits (a : Circle → D × Normal →L[ℝ] F) : Prop :=
  ∃ Q : Circle → Normal →L[ℝ] Normal, Smooth Q ∧ (∀ x, (Q x).IsInvertible) ∧
    ∃ B : E 2 → D × Normal →L[ℝ] F, ContDiff ℝ ∞ B ∧ (∀ z, Injective (B z)) ∧
      ∀ (x : Circle) u v, B x.val (u,v) = a x (u,Q x v)

lemma base {a : Circle → E 0 × Normal →L[ℝ] Normal}
    (ha : Smooth a) (hi : ∀ x, Injective (a x)) : Fits a := by
  let L (x) := (a x).comp (ContinuousLinearMap.inr ℝ (E 0) Normal)
  have hL : Smooth L := precomp ha _
  have he (x) : (L x).IsInvertible := invertible rfl
    fun _ _ h => congrArg Prod.snd (hi x h)
  refine ⟨fun x => (L x).inverse,?_,fun x => (he x).inverse,
    fun _ => ContinuousLinearMap.snd ℝ (E 0) Normal,contDiff_const,?_,?_⟩
  · exact fun x => (he x).contDiffAt_map_inverse.contMDiffAt.comp x (hL x)
  · exact fun _ _ _ h => Prod.ext (Subsingleton.elim _ _) h
  · intro x u v
    rw [show u = 0 from Subsingleton.elim _ _]
    exact (he x).inverse_apply_eq.mp (rfl : (L x).inverse v = _)

def change (a : Circle → D × Normal →L[ℝ] F) (d : D' ≃L[ℝ] D) (e : E 2 → F ≃L[ℝ] F')
    (x : Circle) :=
  (e x.val).toContinuousLinearMap.comp
    ((a x).comp (d.prodCongr (ContinuousLinearEquiv.refl ℝ Normal)).toContinuousLinearMap)

lemma transport {a : Circle → D × Normal →L[ℝ] F} (d : D' ≃L[ℝ] D)
    (e : E 2 → F ≃L[ℝ] F') (he : ContDiff ℝ ∞ (fun z => (e z).symm.toContinuousLinearMap))
    (h : Fits (change a d e)) : Fits a := by
  obtain ⟨Q,hQ,hQi,B,hB,hBi,hp⟩ := h
  let R := d.symm.prodCongr (ContinuousLinearEquiv.refl ℝ Normal)
  refine ⟨Q,hQ,hQi,fun z => (e z).symm.toContinuousLinearMap.comp
      ((B z).comp R.toContinuousLinearMap),?_,?_,?_⟩
  · exact he.clm_comp (hB.clm_comp contDiff_const)
  · exact fun z => (e z).symm.injective.comp ((hBi z).comp R.injective)
  · intro x u v
    change (e x.val).symm (B x.val (d.symm u,v)) = _
    rw [hp]
    change (e x.val).symm (e x.val (a x (d (d.symm u),Q x v))) = _
    rw [d.apply_symm_apply,(e x.val).symm_apply_apply]

section Block

variable (a : Circle → (D × ℝ) × Normal →L[ℝ] F × ℝ)

def up : D × Normal →L[ℝ] (D × ℝ) × Normal :=
  (ContinuousLinearMap.inl ℝ D ℝ).prodMap (ContinuousLinearMap.id ℝ _)

def down : (D × ℝ) × Normal →L[ℝ] D × Normal :=
  (ContinuousLinearMap.fst ℝ D ℝ).prodMap (ContinuousLinearMap.id ℝ _)

def smaller (x : Circle) : D × Normal →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ F ℝ).comp ((a x).comp up)

variable {a} {r : Circle → ℝ}

lemma smaller_smooth (ha : Smooth a) : Smooth (smaller a) :=
  postcomp (precomp ha up) _

lemma smaller_injective (hi : ∀ x, Injective (a x)) (hr : ∀ x, 0 < r x)
    (h : ∀ x t, a x ((0,t),0) = (0,t * r x)) (x) : Injective (smaller a x) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨u,v⟩ he
  change (a x ((u,0),v)).1 = 0 at he
  have hh : a x ((u,0),v) = a x ((0,(a x ((u,0),v)).2 / r x),0) := by
    rw [h,div_mul_cancel₀ _ (hr x).ne']
    exact Prod.ext he rfl
  exact congrArg down (hi x hh)

lemma smaller_eq (h : ∀ x t, a x ((0,t),0) = (0,t * r x))
    (x : Circle) (u : D) (t : ℝ) (v : Normal) :
    smaller a x (u,v) = (a x ((u,t),v)).1 := by
  have he : ((u,t),v) = ((u,0),v) + ((0,t),0) := by simp
  rw [he,map_add,h,Prod.fst_add,add_zero]
  rfl

def row (a : Circle → (D × ℝ) × Normal →L[ℝ] F × ℝ)
    (Q : Circle → Normal →L[ℝ] Normal) (x : Circle) : (D × ℝ) × Normal →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ F ℝ).comp
    ((a x).comp ((ContinuousLinearMap.id ℝ _).prodMap (Q x)))

def height : (D × ℝ) × Normal →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ D ℝ).comp (ContinuousLinearMap.fst ℝ _ _)

lemma row_smooth {Q : Circle → Normal →L[ℝ] Normal} (ha : Smooth a) (hQ : Smooth Q) :
    Smooth (row a Q) :=
  postcomp (a := fun x => (a x).comp ((ContinuousLinearMap.id ℝ _).prodMap (Q x)))
    (fun x => (ha x).clm_comp (contMDiffAt_const.clm_prodMap (hQ x))) _

lemma row_nonzero (Q : Circle → Normal →L[ℝ] Normal) (hr : ∀ x, 0 < r x)
    (h : ∀ x t, a x ((0,t),0) = (0,t * r x)) (z : E 2) :
    0 < spread (row a Q) height z ((0,1),0) := by
  have he (x) : row a Q x ((0,1),0) = r x := by
    change (a x ((0,1),Q x 0)).2 = _
    rw [map_zero,h,one_mul]
  change 0 < (1 - bump 1 z) * row a Q (angle z) ((0,1),0) + bump 1 z * 1
  rw [he,mul_one]
  have hb : 0 ≤ bump 1 z := (bump 1).nonneg
  rcases (bump 1).le_one (x := z) |>.eq_or_lt with h₁ | h₁
  · simp [h₁]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) (hr _)) hb

end Block

lemma lift [FiniteDimensional ℝ D] {a : Circle → (D × ℝ) × Normal →L[ℝ] F × ℝ} {r : Circle → ℝ}
    (ha : Smooth a) (hr : ∀ x, 0 < r x)
    (h : ∀ x t, a x ((0,t),0) = (0,t * r x)) (hs : Fits (smaller a)) : Fits a := by
  obtain ⟨Q,hQ,hQi,B,hB,hBi,hp⟩ := hs
  let L := spread (row a Q) height
  have hL := spread_smooth (row_smooth ha hQ) height
  refine ⟨Q,hQ,hQi,fun z => ((B z).comp down).prod (L z),?_,?_,?_⟩
  · apply linear_smooth
    intro w
    exact (hB.clm_apply (contDiff_const (c := down w))).prodMk
      (hL.clm_apply (contDiff_const (c := w)))
  · intro z
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨u,t⟩,v⟩ he
    have hb : B z (u,v) = B z 0 := by rw [map_zero]; exact congrArg Prod.fst he
    obtain ⟨rfl,rfl⟩ : u = 0 ∧ v = 0 :=
      ⟨congrArg Prod.fst (hBi z hb),congrArg Prod.snd (hBi z hb)⟩
    have hh : L z ((0,t),0) = 0 := congrArg Prod.snd he
    have heq : (((0,t),0) : (D × ℝ) × Normal) = t • ((0,1),0) := by
      simp [Prod.smul_mk]
    rw [heq,map_smul,smul_eq_mul] at hh
    have ht := (mul_eq_zero.mp hh).resolve_right (row_nonzero Q hr h z).ne'
    rw [ht]
    rfl
  · rintro x ⟨u,t⟩ v
    apply Prod.ext
    · change B x.val (u,v) = (a x ((u,t),Q x v)).1
      rw [hp,smaller_eq h]
    · change spread (row a Q) height x.val ((u,t),v) = _
      rw [spread_val]
      rfl

lemma change_smooth {a : Circle → D × Normal →L[ℝ] F} (ha : Smooth a)
    (d : D' ≃L[ℝ] D) {e : E 2 → F ≃L[ℝ] F'}
    (he : ContDiff ℝ ∞ (fun z => (e z).toContinuousLinearMap)) : Smooth (change a d e) := by
  have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : Smooth (fun x : Circle => (e x.val).toContinuousLinearMap) :=
    he.contMDiff.comp contMDiff_coe_sphere
  exact hs.clm_comp (precomp ha _)

lemma change_injective {a : Circle → D × Normal →L[ℝ] F} (hi : ∀ x, Injective (a x))
    (d : D' ≃L[ℝ] D) (e : E 2 → F ≃L[ℝ] F') (x) : Injective (change a d e x) :=
  (e x.val).injective.comp ((hi x).comp
    (d.prodCongr (ContinuousLinearEquiv.refl ℝ Normal)).injective)

theorem columns (n : ℕ) {a : Circle → E n × Normal →L[ℝ] E (4+n)}
    (ha : Smooth a) (hi : ∀ x, Injective (a x)) : Fits a := by
  induction n with
  | zero => exact base ha hi
  | succ n ih =>
    let v (x) := a x (axis n,0)
    have hv : Smooth v := ha.clm_apply (contMDiff_const (c := (axis n,0)))
    have hn (x : Circle) : v x ≠ 0 := by
      intro h
      have he : axis n = 0 := congrArg Prod.fst (hi x (h.trans (map_zero (a x)).symm))
      exact (norm_ne_zero_iff.mp (by rw [axis_unit]; exact one_ne_zero)) he
    obtain ⟨e,he,he',haxis⟩ := split_axis (v := v) (n := 4+n) (by omega) hv hn
    let b := change a (stack n) e
    have hb : Smooth b := change_smooth ha _ he
    have hbi := change_injective hi (stack n) e
    have hr (x : Circle) := norm_pos_iff.mpr (hn x)
    have heq (x : Circle) (t : ℝ) : b x ((0,t),0) = (0,t * ‖v x‖) := by
      change e x.val (a x (stack n (0,t),0)) = _
      have h : (stack n (0,t),(0 : Normal)) = t • (axis n,0) := by
        rw [axis,Prod.smul_mk,smul_zero,← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
      rw [h,map_smul,map_smul,show a x (axis n,0) = v x from rfl,haxis,
        Prod.smul_mk,smul_zero,smul_eq_mul]
    exact transport (stack n) e he'
      (lift hb hr heq (ih (smaller_smooth hb) (smaller_injective hbi hr heq)))

theorem fit [FiniteDimensional ℝ D] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ F = Module.finrank ℝ D + 4)
    {a : Circle → D × Normal →L[ℝ] F} (ha : Smooth a)
    (hi : ∀ x, Injective (a x)) : Fits a := by
  let n := Module.finrank ℝ D
  let d : E n ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let e : F ≃L[ℝ] E (4+n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin,hd,add_comm])
  apply transport d (fun _ => e) contDiff_const
  exact columns n (change_smooth ha d contDiff_const) (change_injective hi d _)

end TwoLink.External.FrameTube.Match
