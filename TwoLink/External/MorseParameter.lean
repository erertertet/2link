module

public import TwoLink.External.SardAt

/-!
# A parameter version of Sard's theorem

Suppose one summand of the parameter space acts by translations
on the target of a smooth family. Subtracting the family value in
that summand parametrizes the zero set. Regular values of the
parameter projection yield transverse slices.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology
open Function Set Filter MeasureTheory

variable {A B T : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {G : A × T → B} {x : A} {t : T} {j : B →L[ℝ] T}

lemma translation_deriv (hd : DifferentiableAt ℝ G (x,t))
    (h : ∀ w, G (x,t + j w) = G (x,t) + w) (v : B) :
    fderiv ℝ G (x,t) (0,j v) = v := by
  let f (w : B) := (x,t + j w)
  have hf : HasFDerivAt f ((0 : B →L[ℝ] A).prod j) 0 :=
    (hasFDerivAt_const x 0).prodMk (j.hasFDerivAt.const_add t)
  have he : f 0 = (x,t) := by simp [f]
  have hd' : HasFDerivAt G (fderiv ℝ G (x,t)) (f 0) := he.symm ▸ hd.hasFDerivAt
  have ha : G ∘ f = (fun w => G (x,t) + w) := funext h
  have hh := hd'.comp _ hf
  rw [ha] at hh
  exact DFunLike.congr_fun (hh.unique ((hasFDerivAt_id _).const_add (G (x,t)))) v

lemma regular_slice (hd : DifferentiableAt ℝ G (x,t))
    (h : ∀ w, G (x,t + j w) = G (x,t) + w)
    (hr : Surjective (fderiv ℝ (fun z => z.2 - j (G z)) (x,t))) :
    Surjective (fderiv ℝ (fun y => G (y,t)) x) := by
  have h₁ := (hasFDerivAt_snd (p := (x,t)) (𝕜 := ℝ)).sub (j.hasFDerivAt.comp _ hd.hasFDerivAt)
  have h₂ := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  rw [show (fun y => G (y,t)) = G ∘ (fun y => (id y,t)) from rfl,h₂.fderiv]
  change Surjective (fderiv ℝ (Prod.snd - j ∘ G) (x,t)) at hr
  rw [h₁.fderiv] at hr
  intro w
  obtain ⟨⟨a,u⟩,hu⟩ := hr (-j w)
  let L := fderiv ℝ G (x,t)
  change u - j (L (a,u)) = -j w at hu
  have he : j (L (a,u) - w) = u := by
    rw [map_sub,sub_eq_add_neg,add_comm]
    exact (sub_eq_iff_eq_add.mp hu).symm
  have hh := translation_deriv hd h (L (a,u) - w)
  rw [he] at hh
  refine ⟨a,?_⟩
  change L (a,0) = w
  rw [show (a,(0 : T)) = (a,u) - (0,u) by simp, map_sub,hh,sub_sub_cancel]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ T] {U : Set A}

theorem ae_slice [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsAddHaarMeasure]
    (hs : ∀ x ∈ U, ∀ t, ContDiffAt ℝ ∞ G (x,t))
    (h : ∀ x ∈ U, ∀ t w, G (x,t + j w) = G (x,t) + w) :
    ∀ᵐ t ∂μ, Sard.Regular (fun y => G (y,t)) U 0 := by
  let Φ (z : A × T) := z.2 - j (G z)
  have hd : ∀ z ∈ U ×ˢ univ, ContDiffAt ℝ ∞ Φ z :=
    fun z hz => contDiffAt_snd.sub (j.contDiff.contDiffAt.comp z (hs z.1 hz.1 z.2))
  filter_upwards [Sard.ae_regular_at μ hd] with t ht
  intro x hx hg
  apply regular_slice ((hs x hx t).differentiableAt (by simp)) (h x hx t)
  exact ht (x,t) ⟨hx,mem_univ _⟩ (by simp [Φ,hg])

theorem dense_slices {ι : Type} [Countable ι] {V : ι → Set A}
    {F : ι → A × T → B} {J : ι → B →L[ℝ] T}
    (hs : ∀ i x, x ∈ V i → ∀ t, ContDiffAt ℝ ∞ (F i) (x,t))
    (h : ∀ i x, x ∈ V i → ∀ t w, F i (x,t + J i w) = F i (x,t) + w) :
    Dense {t | ∀ i, Sard.Regular (fun y => F i (y,t)) (V i) 0} := by
  let _ := borel T
  have : BorelSpace T := ⟨rfl⟩
  exact Sard.dense_of_ae (ae_all_iff.mpr fun i => ae_slice Measure.addHaar (hs i) (h i))

end TwoLink.External.Morse
