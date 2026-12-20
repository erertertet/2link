module

public import TwoLink.External.CurveTwist

/-!
# Isotopy between two twists of equal sign

The difference of the two real lifts vanishes on both ends of the
annulus. Multiplying this difference by normalized height gives an
ambient diffeomorphism of the product with no motion at the bottom.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Filter Topology Set Function Manifold
open scoped ContDiff Manifold

def correction (ρ σ : ℝ → ℝ) (z : ℝ × ℝ) := (z.1+2)/4 * (σ z.2 - ρ z.2)

variable {ρ σ : ℝ → ℝ} {s : ℝ}

lemma Profile.correction_supported (h : Profile s ρ) (k : Profile s σ) :
    Supported (correction ρ σ) := by
  obtain ⟨l,r,_,hl,hr⟩ := h.ends
  obtain ⟨l',r',_,hl',hr'⟩ := k.ends
  refine ⟨min l l',max r r',fun t u hu => ⟨0,?_⟩⟩
  rcases le_or_gt u (min l l') with h|h
  · simp [correction,hl u (le_min_iff.mp h).1,hl' u (le_min_iff.mp h).2]
  have hh : max r r' ≤ u := le_of_not_ge fun h' => hu ⟨h.le,h'⟩
  simp [correction,hr u (max_le_iff.mp hh).1,hr' u (max_le_iff.mp hh).2]

lemma Profile.correction_smooth (h : Profile s ρ) (k : Profile s σ) :
    ContDiff ℝ ∞ (correction ρ σ) := by
  exact ((contDiff_fst.add contDiff_const).div_const _).mul
    ((k.smooth.comp contDiff_snd).sub (h.smooth.comp contDiff_snd))

namespace Tube

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X] [T2Space X]
  {Z : Tube X} {D E : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X}

abbrev clockModel := (𝓡 2).prod 𝓘(ℝ,ℝ)

def profileMotion (hZ : Z.Smooth) (h : Profile s ρ) (k : Profile s σ) :
    (X × ℝ) ≃ₘ⟮clockModel,clockModel⟯ (X × ℝ) where
  toFun z := (family hZ (h.correction_smooth k) (h.correction_supported k) z.2 z.1,z.2)
  invFun z := ((family hZ (h.correction_smooth k) (h.correction_supported k) z.2).symm z.1,z.2)
  left_inv _ := Prod.ext (Diffeomorph.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Diffeomorph.apply_symm_apply _ _) rfl
  contMDiff_toFun :=
    ((family_smooth hZ (h.correction_smooth k) (h.correction_supported k)).comp
      (contMDiff_snd.prodMk contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun :=
    ((family_inverse_smooth hZ (h.correction_smooth k) (h.correction_supported k)).comp
      (contMDiff_snd.prodMk contMDiff_fst)).prodMk contMDiff_snd

lemma profileMotion_start (hZ : Z.Smooth) (h : Profile s ρ) (k : Profile s σ) (x : X) :
    profileMotion hZ h k (x,-2) = (x,-2) := by
  refine Prod.ext ?_ rfl
  change family hZ _ _ (-2) x = x
  by_cases hx : x ∈ range Z.map
  · obtain ⟨⟨a,t⟩,rfl⟩ := hx
    rw [family_map]
    simp [correction]
  exact family_out _ _ _ _ hx

theorem Dehn.interpolate (hZ : Z.Smooth) (hD : Z.Dehn D s) (hE : Z.Dehn E s) :
    ∃ F : (X × ℝ) ≃ₘ⟮clockModel,clockModel⟯ (X × ℝ),
      (∀ z, (F z).2 = z.2) ∧ (∀ x, F (x,-2) = (x,-2)) ∧ ∀ x, F (D x,2) = (E x,2) := by
  obtain ⟨ρ,h,h₁,h₂⟩ := hD
  obtain ⟨σ,k,k₁,k₂⟩ := hE
  refine ⟨profileMotion hZ h k,fun _ => rfl,profileMotion_start hZ h k,fun x => Prod.ext ?_ rfl⟩
  change family hZ _ _ 2 (D x) = E x
  by_cases hx : x ∈ range Z.map
  · obtain ⟨⟨a,t⟩,rfl⟩ := hx
    rw [h₁,k₁,family_map,← rotate_add]
    have he : correction ρ σ (2,t) + ρ t = σ t := by unfold correction;dsimp;ring
    rw [he]
  rw [h₂ _ hx,k₂ _ hx,family_out _ _ _ _ hx]

end Tube
end TwoLink.External.Curve
