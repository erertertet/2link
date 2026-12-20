module

public import TwoLink.External.MorseCritical

/-!
# Smooth reduction to a fixed nondegenerate quadratic form

Near a perfect symmetric form B, solve for a bilinear form R by
the inverse function theorem. The equation on the full space of
bilinear forms has derivative the identity at zero. Its diagonal
gives a change of variables from a varying form to B.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology
open Function Set Filter Metric

abbrev Form (n : ℕ) := E n →L[ℝ] Dual n

namespace Square

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def poly (P : V) (A : V →L[ℝ] V →L[ℝ] V) (v : V) : V :=
  P + (v + (1/4 : ℝ) • A v v)

lemma poly_smooth (P : V) (A : V →L[ℝ] V →L[ℝ] V) : ContDiff ℝ ∞ (poly P A) :=
  contDiff_const.add (contDiff_id.add (contDiff_const.smul (A.contDiff.clm_apply contDiff_id)))

lemma poly_derivative (P : V) (A : V →L[ℝ] V →L[ℝ] V) :
    fderiv ℝ (poly P A) 0 = ContinuousLinearMap.id ℝ _ := by
  have h : HasFDerivAt (𝕜 := ℝ) (fun v => A v v) 0 (0 : V) := by
    simpa using (A.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0 : V)))
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) (0 : V)).add (h.const_smul (1/4 : ℝ))).const_add P
  rw [smul_zero,add_zero] at hd
  exact hd.fderiv

lemma poly_zero (P : V) (A : V →L[ℝ] V →L[ℝ] V) : poly P A 0 = P := by simp [poly]

variable {n : ℕ} (B : E n ≃L[ℝ] Dual n)

abbrev Bin (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := W →L[ℝ] W →L[ℝ] W

def correction : Bin (Form n) :=
  let L := (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let M := ContinuousLinearMap.compL ℝ (E n) (Dual n) (E n) B.symm.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ (E n) (E n) (Dual n)).bilinearComp L M

abbrev equation := poly B.toContinuousLinearMap (correction B)

lemma zero : equation B 0 = B.toContinuousLinearMap := poly_zero _ _

lemma smooth : ContDiff ℝ ∞ (equation B) := poly_smooth _ _

lemma derivative : fderiv ℝ (equation B) 0 = ContinuousLinearMap.id ℝ _ :=
  poly_derivative _ _

def change (R : Form n) (x : E n) : E n := x + (1/2 : ℝ) • B.symm (R x)

lemma diagonal (hs : ∀ u v, B u v = B v u) (R : Form n) (x : E n) :
    equation B R x x = B (change B R x) (change B R x) := by
  change B x x + (R x x + (1/4 : ℝ) * R x (B.symm (R x))) = _
  rw [change,map_add B,map_smul B,B.apply_symm_apply]
  change _ = B x (x + (1/2 : ℝ) • B.symm (R x)) +
    (1/2 : ℝ) * R x (x + (1/2 : ℝ) • B.symm (R x))
  rw [map_add,map_smul,map_add,map_smul,hs x (B.symm _),B.apply_symm_apply]
  simp only [smul_eq_mul]
  ring

lemma solve {A : E n → Form n} (ha : A 0 = B.toContinuousLinearMap)
    (hs : ∀ᶠ x in 𝓝 (0 : E n), ContDiffAt ℝ ∞ A x) :
    ∃ R : E n → Form n, R 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : E n), ContDiffAt ℝ ∞ R x ∧ equation B (R x) = A x := by
  have hi : (fderiv ℝ (equation B) 0).IsInvertible := by
    rw [derivative]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  obtain ⟨e,he,hu,_,hc⟩ := Sard.inverse_chart isOpen_univ (smooth B).contDiffOn (mem_univ _) hi
  have he₀ : A 0 = e 0 := by rw [he,zero,ha]
  refine ⟨e.symm ∘ A,by rw [comp_apply,he₀,e.left_inv hu],?_⟩
  have ht := hs.self_of_nhds.continuousAt.preimage_mem_nhds
    (e.open_target.mem_nhds (he₀.symm ▸ e.map_source hu))
  filter_upwards [hs,ht] with x hx hv
  exact ⟨(hc.contDiffAt (e.open_target.mem_nhds hv)).comp _ hx,by
    rw [comp_apply,← he]
    exact e.right_inv hv⟩

lemma eval_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : V → V →L[ℝ] W} (hd : ContDiffAt ℝ ∞ R 0) (hr : R 0 = 0) :
    HasFDerivAt (fun x => R x x) (0 : V →L[ℝ] W) 0 := by
  simpa [hr] using ((hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) (0 : V)))

lemma change_deriv {R : E n → Form n} (hr : R 0 = 0) (hd : ContDiffAt ℝ ∞ R 0) :
    fderiv ℝ (fun x => change B (R x) x) 0 = ContinuousLinearMap.id ℝ _ := by
  have he := (B.symm.toContinuousLinearMap.hasFDerivAt.comp _ (eval_zero hd hr))
  rw [ContinuousLinearMap.comp_zero] at he
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : E n)).add (he.const_smul (1/2 : ℝ))
  rw [smul_zero,add_zero] at h
  exact h.fderiv

theorem reduce (hb : ∀ u v, B u v = B v u) {A : E n → Form n}
    (ha : A 0 = B.toContinuousLinearMap) (hs : ∀ᶠ x in 𝓝 (0 : E n), ContDiffAt ℝ ∞ A x) :
    ∃ e : OpenPartialHomeomorph (E n) (E n), 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, A x x x = B (e x) (e x) := by
  obtain ⟨R,hr,hR⟩ := solve B ha hs
  obtain ⟨U,hu,ho,h₀⟩ := _root_.mem_nhds_iff.mp hR
  let F (x : E n) := change B (R x) x
  have hd : ContDiffOn ℝ ∞ F U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_id.add ((contDiffAt_const (c := (1/2:ℝ))).smul
      (B.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
        ((hu hx).1.clm_apply contDiffAt_id)))
  have hi : (fderiv ℝ F 0).IsInvertible := by
    unfold F
    rw [change_deriv B hr (hu h₀).1]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  obtain ⟨e,he,hm,hsub,hinv⟩ := Sard.inverse_chart ho hd h₀ hi
  refine ⟨e,hm,?_,?_,hinv,?_⟩
  · rw [he]
    simp [F,change]
  · rw [he]
    exact hd.mono hsub
  intro x hx
  rw [← (hu (hsub hx)).2,he]
  exact diagonal B hb (R x) x

end Square
end TwoLink.External.Morse
