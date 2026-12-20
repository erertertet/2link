module

public import TwoLink.External.CurveSlitChart

/-!
# Local labels across a slit

Suppose an embedded arc has its interior in an open set and endpoints
outside. A locally constant labeling off the arc can have a jump or
no jump along the arc. The alternative is constant. In a straightening
rectangle any point off the axis approaches any given point on the
axis along a segment which avoids the slit up to its endpoint.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Slit

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

variable {X α : Type} [TopologicalSpace X]
  {γ : ℝ → X} {L t : ℝ} {S : Set X} {f : X → α}

def off (γ : ℝ → X) (L : ℝ) (S : Set X) := S \ (γ '' Icc 0 L)

def Stable (R : Set X) (f : X → α) (x : X) : Prop :=
  ∃ a, ∀ᶠ y in 𝓝 x, y ∈ R → f y = a

lemma Stable.near {R : Set X} {x : X} (h : Stable R f x) : ∀ᶠ y in 𝓝 x, Stable R f y := by
  obtain ⟨a,ha⟩ := h
  exact ha.eventually_nhds.mono fun _ hy => ⟨a,hy⟩

namespace Rect

variable {B : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (h : Rect γ L S t v B)

include h

lemma dense : ∃ᶠ z in 𝓝 (γ t), z ∈ off γ L S := by
  have hc : Continuous (fun r : ℝ => (t,r)) := continuous_const.prodMk continuous_id
  have hv := (h.continuous.continuousAt h.center).tendsto
  rw [h.axis _ (mem_of_mem_nhds h.center)] at hv
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨r,⟨hr,hr'⟩,hs⟩ := half_near true
    ((hc.continuousAt (x := (0:ℝ))).preimage_mem_nhds (inter_mem h.center (hv hu)))
  exact ⟨v (t,r),hr',h.inside hr,fun he => half_ne hs ((h.slit _ hr).mp he)⟩

lemma stable (hf : LocalOn (off γ L S) f)
    {s : ℝ} (hs : (s,0) ∈ B) (hfs : Stable (off γ L S) f (γ s)) :
    Stable (off γ L S) f (γ t) := by
  obtain ⟨a,ha⟩ := hfs
  refine ⟨a,?_⟩
  filter_upwards [h.range] with y hy hR
  obtain ⟨z,hz,rfl⟩ := hy
  have hn : z.2 ≠ 0 := (h.slit _ hz).not.mp hR.2
  let w (r : ℝ) := (s,(0:ℝ)) + r • (z - (s,(0:ℝ)))
  have hw : Continuous w := by unfold w; fun_prop
  have hm : MapsTo w (Icc 0 1) B := fun _ ht => h.convex.add_smul_sub_mem hs hz ht
  have h₀ : v (w 0) = γ s := by simp [w,h.axis _ hs]
  have h₁ : v (w 1) = v z := by simp [w]
  have hsub : (v ∘ w) '' Ioc 0 1 ⊆ off γ L S := by
    rintro _ ⟨r,hr,rfl⟩
    have hb := hm (Ioc_subset_Icc_self hr)
    refine ⟨h.inside hb,fun he => ?_⟩
    have e := (h.slit _ hb).mp he
    exact mul_ne_zero hr.1.ne' hn (by simpa [w] using e)
  have hc : ContinuousOn (v ∘ w) (Icc 0 1) := h.continuous.comp hw.continuousOn hm
  have hg := hc 0 (left_mem_Icc.mpr zero_le_one)
  unfold ContinuousWithinAt at hg
  rw [comp_apply,h₀] at hg
  have hr := mem_nhdsWithin_iff_eventually.mp (hg ha)
  obtain ⟨r,⟨hr',hs'⟩,hp⟩ := half_near true (inter_mem hr (Iio_mem_nhds zero_lt_one))
  have hri : r ∈ Ioc (0:ℝ) 1 := ⟨hp,le_of_lt hs'⟩
  have hpc := isPreconnected_Ioc.image _ (hc.mono Ioc_subset_Icc_self)
  exact ((hf.mono hsub).constant hpc ⟨1,right_mem_Ioc.mpr zero_lt_one,h₁⟩
    (mem_image_of_mem _ hri)).trans
    (hr' (Ioc_subset_Icc_self hri) (hsub (mem_image_of_mem _ hri)))

end Rect

variable [T2Space X] [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]

theorem stable_arc (hγ : ∀ u, RegularAt γ u) (hi : InjOn γ (Icc 0 L))
    (hS : IsOpen S) (hm : MapsTo γ (Ioo 0 L) S) (hf : LocalOn (off γ L S) f) :
    LocalOn (Ioo 0 L) (Stable (off γ L S) f ∘ γ) := by
  intro t ht
  obtain ⟨v,B,h⟩ := rect hγ hi ht (hS.mem_nhds (hm ht))
  by_cases he : Stable (off γ L S) f (γ t)
  · filter_upwards [(hγ t).1.continuousAt.eventually he.near] with s hs _
    exact propext (iff_of_true hs he)
  · have hc : Continuous (fun s : ℝ => (s,(0:ℝ))) := continuous_id.prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually h.center] with s hs _
    exact propext (iff_of_false (fun h' => he (h.stable hf hs h')) he)


section Extend

omit [T2Space X] [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]

variable {R : Set X}

theorem extend (hR : R ⊆ S) (hd : ∀ x ∈ S, ∃ᶠ y in 𝓝 x, y ∈ R)
    (hs : ∀ x ∈ S, Stable R f x) :
    ∃ g : X → α, LocalOn S g ∧ EqOn g f R := by
  classical
  have h (x : X) : ∃ a, x ∈ S → ∀ᶠ y in 𝓝 x, y ∈ R → f y = a := by
    by_cases hx : x ∈ S
    · exact ⟨_,fun _ => (hs x hx).choose_spec⟩
    · exact ⟨f x,fun h => (hx h).elim⟩
  choose g hg using h
  refine ⟨g,?_,fun x hx => ((hg _ (hR hx)).self_of_nhds hx).symm⟩
  intro x hx
  filter_upwards [(hg _ hx).eventually_nhds] with y hy hy'
  obtain ⟨z,hz,h₁,h₂⟩ := ((hd y hy').and_eventually ((hg _ hy').and hy)).exists
  exact (h₁ hz).symm.trans (h₂ hz)

end Extend

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X] in
lemma parameter {x : X} (h₀ : γ 0 ∉ S) (h₁ : γ L ∉ S)
    (hx : x ∈ S) (hr : x ∉ off γ L S) : ∃ t ∈ Ioo 0 L, γ t = x := by
  have hm : x ∈ γ '' Icc 0 L := by_contra fun hn => hr ⟨hx,hn⟩
  obtain ⟨t,ht,rfl⟩ := hm
  exact ⟨_,⟨ht.1.lt_of_ne (fun h => h₀ (h.symm ▸ hx)),
    ht.2.lt_of_ne (fun h => h₁ (h ▸ hx))⟩,rfl⟩

theorem extension (hγ : ∀ u, RegularAt γ u) (hi : InjOn γ (Icc 0 L))
    (hS : IsOpen S) (hm : MapsTo γ (Ioo 0 L) S) (h₀ : γ 0 ∉ S) (h₁ : γ L ∉ S)
    (hf : LocalOn (off γ L S) f)
    (ha : ∃ a ∈ Ioo 0 L, Stable (off γ L S) f (γ a)) :
    ∃ g : X → α, LocalOn S g ∧ EqOn g f (off γ L S) := by
  apply extend sdiff_subset
  · intro x hx
    by_cases hr : x ∈ off γ L S
    · exact frequently_iff.mpr fun h => ⟨x,mem_of_mem_nhds h,hr⟩
    obtain ⟨t,ht,rfl⟩ := parameter h₀ h₁ hx hr
    obtain ⟨v,B,h⟩ := rect hγ hi ht (hS.mem_nhds hx)
    exact h.dense
  · intro x hx
    by_cases hr : x ∈ off γ L S
    · exact ⟨_,hf x hr⟩
    obtain ⟨t,ht,rfl⟩ := parameter h₀ h₁ hx hr
    obtain ⟨a,hat,ha⟩ := ha
    exact Eq.mp ((stable_arc hγ hi hS hm hf).constant isPreconnected_Ioo hat ht) ha

end TwoLink.External.Curve.Slit
