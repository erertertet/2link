module

public import TwoLink.External.MorseRim
public import TwoLink.External.MorseLevelProduct

/-!
# Identification of the top level of a Morse height

Compactness forces all sufficiently high level sets in the domain
to be full cross-sections of the prescribed collar.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

variable {B : FibreBody} (H : B.Height) (C : B.Collar)

local instance model (A : FibreBody) : ChartedSpace (E (2+1)) A.X := A.charts

local instance smooth_model (A : FibreBody) : IsManifold (𝓡 (2+1)) ∞ A.X := A.manifold

theorem top : Morse.Level 2 H.f 1 := ⟨H.smooth,fun _ hx => H.regular hx⟩

lemma top_boundary (x : H.top.Space) : H.top.incl x ∈ frontier B.K :=
  (H.boundary _).mpr (H.top.height _)

def rimDiffeo : Sphere 2 ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ H.top.Space where
  toFun x := H.top.point (B.c (x,0)) ((H.boundary _).mp (B.rim_frontier x))
  invFun z := (C.inv (H.top.incl z)).1
  left_inv x := congrArg Prod.fst (C.inv_left (C.zero x))
  right_inv z := by
    apply H.top.injective
    obtain ⟨x,hx⟩ := B.boundary ▸ H.top_boundary z
    change B.c ((C.inv (H.top.incl z)).1,0) = H.top.incl z
    change B.c (x,0) = H.top.incl z at hx
    rw [← hx,C.inv_left (C.zero x)]
  contMDiff_toFun x := by
    apply H.top.lift_smooth
    have hc : ContMDiffAt (𝓡 2) RimModel ∞ (fun y : Sphere 2 => (y,(0:ℝ))) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hs := (B.smooth x).self_of_nhds.comp x hc
    exact hs
  contMDiff_invFun z :=
    ((C.inv_smooth (C.covers (H.top_boundary z))).comp z (H.top.incl_smooth z)).fst

lemma rimDiffeo_apply (x : Sphere 2) : H.top.incl (H.rimDiffeo C x) = B.c (x,0) := rfl

lemma rimDiffeo_symm_apply (z : H.top.Space) :
    (H.rimDiffeo C).symm z = (C.inv (H.top.incl z)).1 := rfl

include C in
lemma near_top : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → ∀ y, H.f y = 1-t ↔ ∃ x, B.c (x,t) = y := by
  let U := {y | y ∈ C.target ∧ H.f y = 1-C.time y}
  have hu : frontier B.K ⊆ _root_.interior U := by
    intro y hy
    have ht := C.covers hy
    have he := (C.boundary ht).mp hy
    have hc := ((C.time_smooth ht).continuousAt.tendsto)
    rw [he] at hc
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [C.open_target.mem_nhds ht,hc.eventually H.rim] with z hz he'
    have h := he' (C.inv z).1
    rw [Collar.time,Prod.mk.eta,C.inv_right hz] at h
    exact ⟨hz,h⟩
  have hk := B.compact.inter_right (isOpen_interior (s := U)).isClosed_compl
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ B.K ∩ (_root_.interior U)ᶜ, H.f y < 1-t := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    have h : H.f y < 1 := ((H.mem _).mp hy.1).lt_of_ne fun he =>
      hy.2 (hu ((H.boundary _).mpr he))
    exact (isOpen_lt (H.smooth.continuous.comp continuous_snd)
      (continuous_const.sub continuous_fst)).eventually_mem
      (show H.f y < 1-(0:ℝ) by simpa using h)
  filter_upwards [H.rim,hs] with t ht hd h₀ y
  constructor
  · intro h
    have hm := (H.mem y).mpr (h.trans_le (sub_le_self _ h₀))
    have hy : y ∈ _root_.interior U := by
      by_contra hn
      exact (hd y ⟨hm,hn⟩).ne h
    obtain ⟨hz,he⟩ := interior_subset hy
    have he' : t = (C.inv y).2 := sub_right_injective (h.symm.trans he)
    exact ⟨(C.inv y).1,by rw [he',Prod.mk.eta,C.inv_right hz]⟩
  rintro ⟨x,rfl⟩
  exact ht x

end TwoLink.External.FibreBody.Height
