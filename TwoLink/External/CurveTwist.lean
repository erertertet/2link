module

public import TwoLink.External.CurveRotate

/-!
# Smooth families of annular twists

A jointly smooth angle, integral off a fixed compact transverse interval,
gives a smooth family of surface diffeomorphisms. Their inverses form
the family with opposite angle.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

def Supported (θ : ℝ × ℝ → ℝ) : Prop :=
  ∃ l r : ℝ, ∀ t u : ℝ, u ∉ Icc l r → ∃ n : ℤ, θ (t,u) = n

lemma Supported.neg {θ : ℝ × ℝ → ℝ} (h : Supported θ) :
    Supported (fun z => -θ z) := by
  obtain ⟨l,r,h⟩ := h
  refine ⟨l,r,fun t u hu => ?_⟩
  obtain ⟨n,hn⟩ := h t u hu
  exact ⟨-n,by simp [hn]⟩

lemma Profile.supported {s : ℝ} {ρ : ℝ → ℝ} (h : Profile s ρ) :
    Supported (fun z => ρ z.2) := by
  obtain ⟨l,r,_,hl,hr⟩ := h.ends
  refine ⟨l,r,fun _ u hu => ?_⟩
  change ∃ n : ℤ, ρ u = n
  rcases le_or_gt u l with he|he
  · exact ⟨0,by rw [hl _ he,Int.cast_zero]⟩
  have hu' : r ≤ u := le_of_not_ge (fun h => hu ⟨he.le,h⟩)
  rw [hr _ hu']
  rcases h.sign with rfl|rfl
  · exact ⟨1,by norm_num⟩
  · exact ⟨-1,by norm_num⟩

namespace Tube

variable {X : Type} [TopologicalSpace X] (Z : Tube X)

open Classical in
def action (θ : ℝ × ℝ → ℝ) (t : ℝ) (p : X) : X :=
  if p ∈ range Z.map then Z.map (rotate (θ (t,Z.scalar p)) (Z.base p),Z.scalar p) else p

lemma action_map (θ : ℝ × ℝ → ℝ) (t : ℝ) (x : Sphere 1) (v : ℝ) :
    Z.action θ t (Z.map (x,v)) = Z.map (rotate (θ (t,v)) x,v) := by
  rw [action,ite_eq_left (mem_range_self _),scalar_map,base_map]

lemma action_out (θ : ℝ × ℝ → ℝ) (t : ℝ) {p : X} (hp : p ∉ range Z.map) :
    Z.action θ t p = p := ite_eq_right hp

variable {Z} {θ : ℝ × ℝ → ℝ}

lemma action_inverse (Z : Tube X) (t : ℝ) :
    LeftInverse (Z.action (fun z => -θ z) t) (Z.action θ t) := by
  intro p
  by_cases hp : p ∈ range Z.map
  · obtain ⟨⟨x,u⟩,rfl⟩ := hp
    rw [action_map,action_map,rotate_neg]
  · rw [action_out _ _ _ hp,action_out _ _ _ hp]

lemma inverse_action (Z : Tube X) (t : ℝ) :
    LeftInverse (Z.action θ t) (Z.action (fun z => -θ z) t) := by
  intro p
  by_cases hp : p ∈ range Z.map
  · obtain ⟨⟨x,u⟩,rfl⟩ := hp
    rw [action_map,action_map,rotate_neg']
  · rw [action_out _ _ _ hp,action_out _ _ _ hp]

variable [ChartedSpace (E 2) X] [T2Space X]

theorem action_smooth (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => Z.action θ p.1 p.2) := by
  intro p
  by_cases h : p.2 ∈ range Z.map
  · have h₁ : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡 2)) (𝓡 1) ∞ (fun q : ℝ × X => Z.base q.2) p :=
      (hZ.base h).comp p contMDiffAt_snd
    have h₂ : ContMDiffAt (𝓘(ℝ,ℝ).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (fun q : ℝ × X => Z.scalar q.2) p :=
      (hZ.scalar h).comp p contMDiffAt_snd
    have hr := rotate_smoothAt ((hθ.contMDiff _).comp p (contMDiffAt_fst.prodMk_space h₂)) h₁
    apply ((hZ _).contMDiffAt.comp p (hr.prodMk h₂)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (Z.emb.isOpen_range.mem_nhds h)] with q hq
    exact ite_eq_left hq
  · obtain ⟨l,r,h⟩ := hs
    let K := Z.map '' (univ ×ˢ Icc l r)
    have hk : IsCompact K := (isCompact_univ.prod isCompact_Icc).image Z.emb.continuous
    have hp : p.2 ∉ K := fun h' => ‹p.2 ∉ range Z.map› (image_subset_range _ _ h')
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (hk.isClosed.isOpen_compl.mem_nhds hp)] with q hq
    by_cases hy : q.2 ∈ range Z.map
    · obtain ⟨⟨x,v⟩,he⟩ := hy
      obtain ⟨n,hn⟩ := h q.1 v (fun hv => hq ⟨_,⟨mem_univ _,hv⟩,he⟩)
      rw [← he,action_map,hn,rotate_int]
    · exact action_out _ _ _ hy

def family (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ) (t : ℝ) :
    X ≃ₘ⟮𝓡 2,𝓡 2⟯ X where
  toFun := Z.action θ t
  invFun := Z.action (fun z => -θ z) t
  left_inv := Z.action_inverse t
  right_inv := Z.inverse_action t
  contMDiff_toFun := (action_smooth hZ hθ hs).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (action_smooth hZ hθ.neg hs.neg).comp (contMDiff_const.prodMk contMDiff_id)

lemma family_map (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ)
    (t : ℝ) (x : Sphere 1) (v : ℝ) :
    family hZ hθ hs t (Z.map (x,v)) = Z.map (rotate (θ (t,v)) x,v) :=
  Z.action_map θ t x v

lemma family_out (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ)
    (t : ℝ) {p : X} (hp : p ∉ range Z.map) : family hZ hθ hs t p = p :=
  Z.action_out θ t hp

theorem family_smooth (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × X => family hZ hθ hs p.1 p.2) :=
  action_smooth hZ hθ hs

lemma family_inverse_apply (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ)
    (t : ℝ) (p : X) : (family hZ hθ hs t).symm p = Z.action (fun z => -θ z) t p := rfl

theorem family_inverse_smooth (hZ : Z.Smooth) (hθ : ContDiff ℝ ∞ θ) (hs : Supported θ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × X => (family hZ hθ hs p.1).symm p.2) := by
  simp only [family_inverse_apply]
  exact action_smooth hZ (θ := fun z => -θ z) hθ.neg hs.neg

variable {s : ℝ} {ρ : ℝ → ℝ}

def twist (hZ : Z.Smooth) (hp : Profile s ρ) : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X :=
  family hZ (hp.smooth.comp contDiff_snd) hp.supported 0

lemma twist_map (hZ : Z.Smooth) (hp : Profile s ρ) (x : Sphere 1) (v : ℝ) :
    twist hZ hp (Z.map (x,v)) = Z.map (rotate (ρ v) x,v) :=
  family_map _ _ _ _ _ _

lemma twist_out (hZ : Z.Smooth) (hp : Profile s ρ) {p : X} (he : p ∉ range Z.map) :
    twist hZ hp p = p := family_out _ _ _ _ he

theorem twist_dehn (hZ : Z.Smooth) (hp : Profile s ρ) : Z.Dehn (twist hZ hp) s :=
  ⟨ρ,hp,twist_map hZ hp,fun _ => twist_out hZ hp⟩

end Tube
end TwoLink.External.Curve
