module

public import TwoLink.External.MorseTrack

/-!
# From a normalized product to a track in absolute time
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Track

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold NormalForm

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    {S : Type} [TopologicalSpace S] [ChartedSpace (E n) S]
    {f : X → ℝ} (c δ : ℝ)

def normalizedTime (c δ : ℝ) (hδ : 0 < δ) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ,ℝ),𝓘(ℝ,ℝ)⟯ ℝ where
  toEquiv := ⟨fun t => (t-c)/δ,fun s => c+δ*s,fun t => by
    dsimp only
    rw [mul_div_cancel₀ _ hδ.ne']; ring,fun t => by
    dsimp only
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']⟩
  contMDiff_toFun :=
    (show ContDiff ℝ ∞ (fun t : ℝ => (t-c)/δ) by fun_prop).contMDiff
  contMDiff_invFun :=
    (show ContDiff ℝ ∞ (fun t : ℝ => c+δ*t) by fun_prop).contMDiff

lemma normalized_small {t : ℝ} (ht : t ∈ Icc (c-2*δ) (c+2*δ)) (hd : 0 < δ) :
    |(t-c)/δ| < 3 := by
  rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

def scale (c δ : ℝ) (hδ : 0 < δ) (g : S × ℝ → X)
    (hl : ∀ q, |q.2| < 3 → IsLocalDiffeomorphAt (timeModel n) (𝓡 (n+1)) ∞ g q)
    (hv : ∀ q, |q.2| < 3 → f (g q) = c + δ*q.2)
    (hi : InjOn g (univ ×ˢ Ioo (-3 : ℝ) 3))
    (hf : ∀ w, |f w - c| ≤ 2*δ → ∃ q, |q.2| < 3 ∧ g q = w) :
    Track n f S (c-2*δ) (c+2*δ) where
  go q := g (q.1,(q.2-c)/δ)
  localD q h := by
    have he := product_local (identity_local (𝓡 n) q.1)
      ((normalizedTime c δ hδ).isLocalDiffeomorph q.2)
    exact he.comp _ _ (hl (q.1,(q.2-c)/δ) (normalized_small c δ h hδ))
  value q h := by
    have hc : Continuous (fun z : S × ℝ => |(z.2-c)/δ|) := by fun_prop
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (normalized_small c δ h hδ))] with z hz
    rw [hv _ hz]
    exact (normalizedTime c δ hδ).symm_apply_apply _
  inj t h u v e := by
    have hm (w : S) : (w,(t-c)/δ) ∈ univ ×ˢ Ioo (-3 : ℝ) 3 :=
      ⟨mem_univ _,abs_lt.mp (normalized_small c δ h hδ)⟩
    exact (Prod.mk.inj (hi (hm u) (hm v) e)).1
  full w h := by
    obtain ⟨⟨u,t⟩,ht,rfl⟩ := hf w (abs_le.mpr (by constructor <;> linarith [h.1,h.2]))
    refine ⟨u,?_⟩
    rw [hv _ ht,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']

end TwoLink.External.Morse.Track
