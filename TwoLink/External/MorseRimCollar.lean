module

public import TwoLink.External.FibreBody
public import TwoLink.External.MorseRimInverse

/-!
# The two-sided spherical collar of a fibre domain
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold SurgerySpace

attribute [local instance] hausdorff manifold countable

abbrev band (r : ℝ) := (univ : Set (Sphere 2)) ×ˢ ball (0:ℝ) r

structure Collar (B : FibreBody) where
  radius : ℝ
  pos : 0 < radius
  inj : InjOn B.c (band radius)
  regular : ∀ q ∈ band radius, IsLocalDiffeomorphAt RimModel (𝓡 3) ∞ B.c q
  side : ∀ q ∈ band radius, B.c q ∈ B.K ↔ 0 ≤ q.2

namespace Collar

variable {B : FibreBody} (C : B.Collar)

abbrev source := band C.radius

abbrev target := B.c '' C.source

lemma open_source : IsOpen C.source := isOpen_univ.prod isOpen_ball

lemma zero (x : Sphere 2) : (x,0) ∈ C.source := ⟨mem_univ _,mem_ball_self C.pos⟩

lemma open_target : IsOpen C.target := by
  have hl : IsLocalDiffeomorphOn RimModel (𝓡 3) ∞ B.c C.source := fun q => C.regular _ q.property
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨e,he,h⟩ := hl.isLocalHomeomorphOn x hx
  unfold target
  rw [h]
  exact mem_of_superset ((e.isOpen_image_of_subset_source (C.open_source.inter e.open_source)
    inter_subset_right).mem_nhds ⟨x,⟨hx,he⟩,rfl⟩) (image_mono inter_subset_left)

lemma covers : frontier B.K ⊆ C.target := by
  rw [B.boundary]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,C.zero x,rfl⟩

local instance : Nonempty (Sphere 2 × ℝ) := ⟨pole 2,0⟩

def inv : B.X → Sphere 2 × ℝ := invFunOn B.c C.source

lemma inv_mem {x : B.X} (hx : x ∈ C.target) : C.inv x ∈ C.source := invFunOn_mem hx

lemma inv_right {x : B.X} (hx : x ∈ C.target) : B.c (C.inv x) = x := invFunOn_eq hx

lemma inv_left {q : Sphere 2 × ℝ} (hq : q ∈ C.source) : C.inv (B.c q) = q :=
  C.inj.leftInvOn_invFunOn hq

lemma inv_smooth {x : B.X} (hx : x ∈ C.target) :
    ContMDiffAt (𝓡 3) RimModel ∞ C.inv x := by
  obtain ⟨q,hq,rfl⟩ := hx
  have h := C.regular _ hq
  have he : h.localInverse.toPartialEquiv (B.c q) = q :=
    h.localInverse_eventuallyEq_left.self_of_nhds
  have hm := h.continuousAt_localInverse.preimage_mem_nhds
    (C.open_source.mem_nhds (by rw [he]; exact hq))
  apply h.contMDiffAt_localInverse.congr_of_eventuallyEq
  filter_upwards [C.open_target.mem_nhds ⟨q,hq,rfl⟩,h.localInverse_eventuallyEq_right,hm] with y hy hr hs
  exact C.inj (C.inv_mem hy) hs ((C.inv_right hy).trans hr.symm)

def e : PartialDiffeomorph RimModel (𝓡 3) (Sphere 2 × ℝ) B.X ∞ :=
  ⟨C.inj.toPartialEquiv B.c C.source,C.open_source,C.open_target,
    fun q hq => (C.regular q hq).contMDiffAt.contMDiffWithinAt,
    fun _ hx => (C.inv_smooth hx).contMDiffWithinAt⟩

def time (x : B.X) := (C.inv x).2

lemma time_smooth {x : B.X} (hx : x ∈ C.target) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ C.time x := (C.inv_smooth hx).snd

lemma time_eq {q : Sphere 2 × ℝ} (hq : q ∈ C.source) : C.time (B.c q) = q.2 := by
  rw [time,C.inv_left hq]

lemma mem {x : B.X} (hx : x ∈ C.target) : x ∈ B.K ↔ 0 ≤ C.time x := by
  have h := C.side _ (C.inv_mem hx)
  rw [C.inv_right hx] at h
  exact h

lemma boundary {x : B.X} (hx : x ∈ C.target) : x ∈ frontier B.K ↔ C.time x = 0 := by
  rw [B.boundary]
  constructor
  · rintro ⟨y,rfl⟩
    exact C.time_eq (C.zero y)
  intro h
  refine ⟨(C.inv x).1,?_⟩
  change (C.inv x).2 = 0 at h
  change B.c ((C.inv x).1,0) = x
  rw [← h,Prod.mk.eta,C.inv_right hx]

lemma near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, C.time (B.c (x,t)) = t := by
  filter_upwards [ball_mem_nhds _ C.pos] with t ht x
  exact C.time_eq ⟨mem_univ _,ht⟩

end Collar
end TwoLink.External.FibreBody
