module

public import TwoLink.External.FramePlus

/-!
# Gluing two stable frames across an open overlap

The second piece can be given by an arbitrary open parametrization.
Smoothness of the frame is checked by composing with a local inverse
of the parametrization containing each point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Product.StableOn

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {A H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ A H}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
    {U W : TopologicalSpace.Opens Y} {k : ℕ} {j : M → Y}

abbrev Value (y : Y) (k : ℕ) := E (5+k) ≃L[ℝ] (TangentSpace (𝓡 5) y × E k)

lemma local_smooth (B : ∀ y : U, Value y.val k) (R : Stable J j k)
    (h : ∀ (y : U) x, j x = y.val → B y = R.basis x)
    {x : M} (hl : IsLocalDiffeomorphAt J (𝓡 5) ∞ j x)
    {y : U} (hx : j x = y.val) {p : Y} (hp : y.val ∈ (chart p).source) :
    ContMDiffAt (𝓡 5) 𝓘(ℝ,E (5+k) →L[ℝ] (E 5 × E k)) ∞
      (fun z : U => (stabilizedCoord k p z.val).comp (B z).toContinuousLinearMap) y := by
  have hs : y.val ∈ hl.localInverse.source := hx ▸ hl.localInverse_mem_source
  have hc := (hl.contMDiffOn_localInverse.contMDiffAt
    (hl.localInverse_open_source.mem_nhds hs)).comp y (contMDiff_subtypeVal y)
  have hh := R.smooth p (hl.localInverse y.val) (by rwa [hl.localInverse_right_inv hs])
  apply (hh.comp y hc).congr_of_eventuallyEq
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (hl.localInverse_open_source.mem_nhds hs)] with z hz
  have he := hl.localInverse_right_inv hz
  simp only [comp_apply,h z _ he,stabilizedCoord,coord]
  rw [he]
  rfl

lemma exists_value (F : StableOn W k) (R : Stable J j k)
    (hi : Injective j) (h : ∀ x (hx : j x ∈ W), F.basis ⟨j x,hx⟩ = R.basis x)
    (y : Y) (hy : y ∈ (W : Set Y) ∪ range j) :
    ∃ B : Value y k, (∀ hw : y ∈ W, B = F.basis ⟨y,hw⟩) ∧
      ∀ x, j x = y → B = R.basis x := by
  by_cases hw : y ∈ W
  · refine ⟨F.basis ⟨y,hw⟩,fun _ => rfl,?_⟩
    rintro x rfl
    exact h x hw
  · obtain ⟨x,rfl⟩ := hy.resolve_left hw
    refine ⟨R.basis x,fun hh => (hw hh).elim,?_⟩
    intro z hz
    obtain rfl := hi hz
    rfl

variable [IsManifold (𝓡 5) ∞ Y]

theorem glue (F : StableOn W k) (R : Stable J j k)
    (hi : Injective j) (hl : IsLocalDiffeomorph J (𝓡 5) ∞ j)
    (h : ∀ x (hx : j x ∈ W), F.basis ⟨j x,hx⟩ = R.basis x)
    (hu : (U : Set Y) ⊆ (W : Set Y) ∪ range j) :
    Nonempty (StableOn U k) := by
  choose B h₁ h₂ using fun y : U => exists_value F R hi h y.val (hu y.property)
  refine ⟨⟨B,?_⟩⟩
  intro p y hp
  rcases hu y.property with hy | ⟨x,hx⟩
  · let _ : Nonempty W := ⟨⟨_,hy⟩⟩
    have hv : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ (Subtype.val : W → Y) :=
      OpenImmersion.localDiffeomorph (IsSmoothEmbedding.of_opens W) W.isOpenEmbedding'
    have hh (z : U) (x : W) (he : x.val = z.val) : B z = F.basis x := by
      have hx : z.val ∈ W := he ▸ x.property
      rw [h₁ z hx,show (⟨z.val,hx⟩ : W) = x from Subtype.ext he.symm]
    exact local_smooth B F hh (hv ⟨y.val,hy⟩) rfl hp
  · exact local_smooth B R h₂ (hl x) hx hp

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [IsManifold (𝓡 5) ∞ X]
    {V : TopologicalSpace.Opens X} {u : Y → X}

/-- Glue a frame on the new parametrization to the pullback of a
frame along a local diffeomorphism on the unchanged part. -/
theorem glue_pull (F : StableOn V k) (R : Stable J j k)
    (hi : Injective j) (hl : IsLocalDiffeomorph J (𝓡 5) ∞ j)
    (hm : ∀ y ∈ W, u y ∈ V) (hd : ∀ y ∈ W, IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ u y)
    (h : ∀ x (hx : j x ∈ W) w,
      ((mfderiv (𝓡 5) (𝓡 5) u (j x)).prodMap (ContinuousLinearMap.id ℝ (E k)))
        (R.basis x w) = F.basis ⟨u (j x),hm _ hx⟩ w)
    (hu : (U : Set Y) ⊆ (W : Set Y) ∪ range j) :
    Nonempty (StableOn U k) := by
  have hf : ContMDiff (𝓡 5) (𝓡 5) ∞ (u ∘ (Subtype.val : W → Y)) :=
    fun x => (hd _ x.property).contMDiffAt.comp x (contMDiff_subtypeVal x)
  let G := F.along hf (fun x => hm _ x.property)
  let H : StableOn W k := G.pull (contMDiff_subtypeVal (U := W)) (fun x => hd _ x.property)
  apply glue H R hi hl _ hu
  intro x hx
  apply ContinuousLinearEquiv.ext
  funext w
  let A := ((hd _ hx).mfderivToContinuousLinearEquiv (by simp)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (E k))
  change A.symm (F.basis ⟨u (j x),hm _ hx⟩ w) = R.basis x w
  exact A.symm_apply_eq.mpr (h x hx w).symm

end TwoLink.External.FrameTube.Product.StableOn
