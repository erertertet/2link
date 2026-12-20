module

public import TwoLink.External.UncapChart

/-!
# Euclidean cells and extension by the identity

A cell is the image of an injective local diffeomorphism from all of Euclidean
space. Compactly supported smooth motions transfer to ambient diffeomorphisms.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Topology Metric Function Filter Manifold Polar
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]

structure Cell (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] where
  map : E 5 → X
  inj : Injective map
  regular : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ map

def PairCover (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] : Prop :=
  ∃ A B : Cell X, ∀ x, x ∈ range A.map ∨ x ∈ range B.map

namespace Cell

variable (A : Cell X)

def inv : X → E 5 := invFun A.map

lemma open_range : IsOpen (range A.map) := A.regular.isOpen_range

lemma continuous : Continuous A.map := A.regular.contMDiff.continuous

lemma left (p : E 5) : A.inv (A.map p) = p := leftInverse_invFun A.inj p

lemma right {x : X} (hx : x ∈ range A.map) : A.map (A.inv x) = x := invFun_eq hx

lemma injOn_inv : InjOn A.inv (range A.map) := fun _ hx _ hy e =>
  (A.right hx).symm.trans ((congrArg A.map e).trans (A.right hy))

lemma inv_diff {x : X} (hx : x ∈ range A.map) :
    ContMDiffAt (𝓡 5) (𝓡 5) ∞ A.inv x ∧ IsDiffImmersionAt (𝓡 5) (𝓡 5) A.inv x := by
  obtain ⟨p,rfl⟩ := hx
  let h := A.regular p
  have he : A.inv =ᶠ[𝓝 (A.map p)] h.localInverse := by
    filter_upwards [A.open_range.mem_nhds (mem_range_self p),
      h.localInverse_eventuallyEq_right] with x hx e
    exact A.inj ((A.right hx).trans e.symm)
  exact ⟨h.contMDiffAt_localInverse.congr_of_eventuallyEq he,
    (h.localInverse_isLocalDiffeomorphAt.isDiffImmersionAt (by simp)).congr he⟩

lemma inv_continuous : ContinuousOn A.inv (range A.map) := fun _ hx =>
  (A.inv_diff hx).1.continuousAt.continuousWithinAt

def move (e : X ≃ₘ⟮𝓡 5,𝓡 5⟯ X) : Cell X where
  map := e ∘ A.map
  inj := e.injective.comp A.inj
  regular x := (A.regular x).comp _ _ (e.isLocalDiffeomorph _)

def center (p : E 5) : Cell X :=
  let D := Motion.dilation p 1 one_pos
  let e : E 5 ≃ₘ⟮𝓡 5,𝓡 5⟯ E 5 := ⟨D.map,D.smooth.contMDiff,D.inverse.contMDiff⟩
  ⟨A.map ∘ e,A.inj.comp e.injective,
    fun x => (e.isLocalDiffeomorph x).comp _ _ (A.regular _)⟩

lemma center_zero (p : E 5) : (A.center p).map 0 = A.map p := by
  change A.map (p + (1 : ℝ) • (0:E 5)) = A.map p
  rw [smul_zero,add_zero]

lemma center_range (p : E 5) : range (A.center p).map = range A.map := by
  change range (A.map ∘ (Motion.dilation p 1 one_pos).map) = range A.map
  rw [range_comp,(Motion.dilation p 1 one_pos).map.surjective.range_eq,image_univ]

open Classical in
def extend (f : E 5 → E 5) (x : X) : X :=
  if x ∈ range A.map then A.map (f (A.inv x)) else x

lemma extend_in (f : E 5 → E 5) {x : X} (h : x ∈ range A.map) :
    A.extend f x = A.map (f (A.inv x)) := ite_eq_left h

lemma extend_map (f : E 5 → E 5) (p : E 5) :
    A.extend f (A.map p) = A.map (f p) := by
  rw [A.extend_in _ (mem_range_self _),A.left]

lemma extend_out (f : E 5 → E 5) {x : X} (h : x ∉ range A.map) :
    A.extend f x = x := ite_eq_right h

lemma extend_mem (f : E 5 → E 5) (x : X) :
    A.extend f x ∈ range A.map ↔ x ∈ range A.map := by
  by_cases h : x ∈ range A.map
  · rw [A.extend_in _ h]
    exact iff_of_true (mem_range_self _) h
  · rw [A.extend_out _ h]

lemma extend_inj {f : E 5 → E 5} {S : Set X}
    (hf : InjOn f (A.map ⁻¹' S)) : InjOn (A.extend f) S := by
  intro x hx y hy he
  have hm := (A.extend_mem f x).symm.trans (he ▸ A.extend_mem f y)
  by_cases h : x ∈ range A.map
  · have h' := hm.mp h
    rw [A.extend_in _ h,A.extend_in _ h'] at he
    apply A.injOn_inv h h'
    exact hf (show A.map (A.inv x) ∈ S by rwa [A.right h])
      (show A.map (A.inv y) ∈ S by rwa [A.right h']) (A.inj he)
  · rwa [A.extend_out _ h,A.extend_out _ (mt hm.mpr h)] at he

lemma extend_germ (f : E 5 → E 5) {x : X} (h : x ∈ range A.map) :
    A.extend f =ᶠ[𝓝 x] A.map ∘ f ∘ A.inv := by
  filter_upwards [A.open_range.mem_nhds h] with y hy
  exact A.extend_in _ hy

variable [T2Space X]

lemma extend_germ_out {f : E 5 → E 5} (hf : ∃ B : ℝ, ∀ z, B < ‖z‖ → f z = z)
    {x : X} (hx : x ∉ range A.map) : A.extend f =ᶠ[𝓝 x] id := by
  obtain ⟨B,hB⟩ := hf
  have hc := ((isCompact_closedBall (0:E 5) B).image A.continuous).isClosed
  have ho : x ∈ (A.map '' closedBall 0 B)ᶜ := fun h => hx (image_subset_range _ _ h)
  filter_upwards [hc.isOpen_compl.mem_nhds ho] with y hy
  by_cases h : y ∈ range A.map
  · obtain ⟨p,rfl⟩ := h
    have hm : p ∉ closedBall 0 B := fun hn => hy (mem_image_of_mem _ hn)
    rw [mem_closedBall,dist_zero_right,not_le] at hm
    rw [A.extend_map,hB _ hm]
    rfl
  · exact A.extend_out _ h

lemma extend_smooth {f : E 5 → E 5} (hf : ∃ B : ℝ, ∀ z, B < ‖z‖ → f z = z)
    {x : X} (hs : ∀ p, A.map p = x → ContMDiffAt (𝓡 5) (𝓡 5) ∞ f p) :
    ContMDiffAt (𝓡 5) (𝓡 5) ∞ (A.extend f) x := by
  by_cases h : x ∈ range A.map
  · exact ((A.regular _).contMDiffAt.comp x
      ((hs _ (A.right h)).comp x (A.inv_diff h).1)).congr_of_eventuallyEq (A.extend_germ _ h)
  · exact contMDiffAt_id.congr_of_eventuallyEq (A.extend_germ_out hf h)

lemma extend_regular {f : E 5 → E 5} (hf : ∃ B : ℝ, ∀ z, B < ‖z‖ → f z = z)
    {x : X} (hs : ∀ p, A.map p = x → IsDiffImmersionAt (𝓡 5) (𝓡 5) f p) :
    IsDiffImmersionAt (𝓡 5) (𝓡 5) (A.extend f) x := by
  by_cases h : x ∈ range A.map
  · have he : IsDiffImmersionAt (𝓡 5) (𝓡 5) (A.map ∘ f ∘ A.inv) x :=
      ((A.regular _).isDiffImmersionAt (by simp)).comp
        ((hs _ (A.right h)).comp (A.inv_diff h).2)
    exact he.congr (A.extend_germ _ h)
  · have hi : IsDiffImmersionAt (𝓡 5) (𝓡 5) id x := by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_id]
      exact injective_id
    exact hi.congr (A.extend_germ_out hf h)

omit [T2Space X] in
lemma extend_left (D : Motion 5) (x : X) :
    A.extend D.map.symm (A.extend D.map x) = x := by
  by_cases h : x ∈ range A.map
  · obtain ⟨p,rfl⟩ := h
    rw [A.extend_map,A.extend_map,D.map.symm_apply_apply]
  · rw [A.extend_out _ h,A.extend_out _ h]

def transfer (D : Motion 5) (hf : ∃ B : ℝ, ∀ z, B < ‖z‖ → D.map z = z) :
    X ≃ₘ⟮𝓡 5,𝓡 5⟯ X where
  toEquiv := ⟨A.extend D.map,A.extend D.map.symm,A.extend_left D,A.extend_left D.symm⟩
  contMDiff_toFun x := A.extend_smooth hf (fun _ _ => D.smooth.contDiffAt.contMDiffAt)
  contMDiff_invFun x := by
    obtain ⟨B,hB⟩ := hf
    have hs : ∃ B : ℝ, ∀ z, B < ‖z‖ → D.map.symm z = z :=
      ⟨B, fun z h => D.map.symm_apply_eq.mpr (hB _ h).symm⟩
    exact A.extend_smooth hs (fun _ _ => D.inverse.contDiffAt.contMDiffAt)

end Cell

end TwoLink.External.Engulf
