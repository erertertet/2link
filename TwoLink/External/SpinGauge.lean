module

public import TwoLink.External.SpinDichotomy
public import TwoLink.External.FrameFit

/-!
# Compatibility after at most one prescribed normal turn

Choose any splitting of the four normal coordinates into two planes.
Put the first plane at the front of the stabilized matrix, apply the
two-choice extension theorem, and restore the original order of columns.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Function Manifold FrameTube FrameTube.Product
open scoped Manifold ContDiff

variable (e : E 4 ≃L[ℝ] E 2 × E 2)

def gauge : Gauge where
  map x := e.symm.toContinuousLinearMap.comp
    (((rotation x).prodMap (ContinuousLinearMap.id ℝ (E 2))).comp e.toContinuousLinearMap)
  smooth := postcomp (precomp (rotation_smooth.clm_prodMap contMDiff_const) _) _
  invertible x := by
    apply Match.invertible rfl
    exact e.symm.injective.comp (((rotation_invertible x).injective.prodMap injective_id).comp
      e.injective)

lemma gauge_apply (x : Sphere 1) (v : E 4) :
    (gauge e).map x v = e.symm (rotation x (e v).1,(e v).2) := rfl

abbrev Rest (k : ℕ) := E 2 × E 2 × E k

def order (k : ℕ) : (E 2 × Rest k) ≃L[ℝ] W 1 4 k :=
  ((ContinuousLinearEquiv.prodAssoc ℝ (E 2) (E 2) (E 2 × E k)).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ _ _)).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr e.symm)

lemma order_twist (k : ℕ) (x : Sphere 1) (u : E 2 × E k) (v : E 4) :
    order e k (((rotation x).prodMap (ContinuousLinearMap.id ℝ (Rest k)))
      ((order e k).symm (u,v))) = (u,(gauge e).map x v) := rfl

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
    [IsManifold (𝓡 5) ∞ Y] {f : P 1 4 → Y} (R : Stable (I 1 4) f k)

theorem matched_or_twisted (hf : IsSmoothEmbedding (I 1 4) (𝓡 5) ∞ f) :
    Matched R ∨ Matched (R.comp (gauge e).twist_smooth) := by
  let A (x : Sphere 1) := (matrix R (x,0)).comp (order e k).toContinuousLinearMap
  have hs : Smooth A := precomp
    ((matrix_smooth R hf.contMDiff).comp (contMDiff_id.prodMk contMDiff_const)) _
  have hd : 0 < Module.finrank ℝ (Rest k) := by
    simp only [Rest,Module.finrank_prod,finrank_euclideanSpace_fin]
    omega
  have hdim : Module.finrank ℝ (FrameSpace k) = 2 + Module.finrank ℝ (Rest k) := by
    simp only [FrameSpace,Rest,Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
    omega
  have hi (x) : (A x).IsInvertible := Match.invertible
    (by rw [Module.finrank_prod,finrank_euclideanSpace_fin,hdim])
    ((matrix_injective R hf _).comp (order e k).injective)
  rcases dichotomy hd hdim hs hi with h|h
  · left
    obtain ⟨B,hB,hBi,he⟩ := h.comp (Extends.const (order e k).symm)
    refine ⟨B,hB,hBi,fun x => ?_⟩
    rw [he]
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (matrix R (x,0)) ((order e k).apply_symm_apply w)
  · right
    obtain ⟨B,hB,hBi,he⟩ := h.comp (Extends.const (order e k).symm)
    refine ⟨B,hB,hBi,fun x => ?_⟩
    rw [he]
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    exact (matrix_twist R (gauge e) hf.contMDiff x u v).symm

end TwoLink.External.Spin
