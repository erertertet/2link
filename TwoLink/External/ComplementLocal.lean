module

public import TwoLink.External.ComplementRadius
public import TwoLink.External.ComplementInverse

/-!
# From a regular parametrization to tubular coordinates

The ambient map adds a vector in the orthogonal complement of the
differential. Near a zero vector its restriction is expressed in the
orthonormal frame above. The frame preserves norm, so the image of a
product with a small ball is the full open disk bundle over that patch.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped ContDiff Topology RealInnerProductSpace

namespace TubeRadius

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Transport a patch through a continuous parametrization. Only
surjectivity onto U is needed for this argument. -/
theorem patch_of_param {f : X → Y} {U : Set X} (hu : IsOpen U)
    {V : Set Z} (hv : IsOpen V) (g : V → X)
    (hg : Continuous g) (hs : U ⊆ Set.range g)
    (e : OpenPartialHomeomorph Z Y) (he : V ⊆ e.source)
    (h : ∀ z : V, f (g z) = e z) : Patch f U := by
  refine ⟨hu,?_,?_⟩
  · intro x hx y hy heq
    obtain ⟨z,rfl⟩ := hs hx
    obtain ⟨w,rfl⟩ := hs hy
    rw [h,h] at heq
    exact congrArg g (Subtype.ext (e.injOn (he z.property) (he w.property) heq))
  · intro W hw ho
    have eq : f '' W = e '' (Subtype.val '' (g ⁻¹' W)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨z,rfl⟩ := hs (hw hx)
        exact ⟨z.val,⟨z,hx,rfl⟩,(h z).symm⟩
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨g z,hz,h z⟩
    rw [eq]
    apply e.isOpen_image_of_subset_source (hv.isOpenEmbedding_subtypeVal.isOpenMap _
      (ho.preimage hg))
    rintro _ ⟨z,_,rfl⟩
    exact he z.property

variable {A : Type} [MetricSpace A] (P : A → Submodule ℝ (E 4)) (f : A → E 4)

def totalMap (p : Total P) : E 4 := f p.val.1 + p.val.2

/-- A parametrization of f near a, with P equal to the true normal plane. -/
def Regular (a : A) : Prop :=
  ∃ e : OpenPartialHomeomorph A (E 2), a ∈ e.source ∧
    ∀ y ∈ e.target, ContDiffAt ℝ 2 (f ∘ e.symm) y ∧
      Function.Injective (fderiv ℝ (f ∘ e.symm) y) ∧
      P (e.symm y) = (LinearMap.range (fderiv ℝ (f ∘ e.symm) y).toLinearMap)ᗮ

def HasFrame (a : A) : Prop :=
  ∃ W : Set A, IsOpen W ∧ a ∈ W ∧
    ∃ F : W → (E 2 →ₗᵢ[ℝ] E 4), Continuous (fun p : W × E 2 => F p.1 p.2) ∧
      ∀ y : W, LinearMap.range (F y).toLinearMap = P y

open TwoLink.External.Frame

theorem regular_patch {a : A} (ha : Regular P f a) :
    HasFrame P a ∧ ∃ U, zeroSection P a ∈ U ∧ Patch (totalMap P f) U := by
  obtain ⟨e,hx,h⟩ := ha
  let F := f ∘ e.symm
  obtain ⟨hf,hi,_⟩ := h _ (e.map_source hx)
  obtain ⟨b,hb⟩ := Frame.complete hi
  obtain ⟨c,hc,he⟩ := offset_chart hf hi hb
  obtain ⟨W,W',ho,hW,ho',hW',hw⟩ := mem_nhds_prod_iff'.mp (c.open_source.mem_nhds hc)
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp (ho'.mem_nhds hW')
  obtain ⟨V,hv,hvo,hx'⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((ho.inter e.open_target).mem_nhds ⟨hW,e.map_source hx⟩)
      (independent_near hf hb))
  have hvt : V ⊆ e.target := fun y hy => (hv hy).1.2
  have hb' (y : E 2) (hy : y ∈ V) :
      LinearIndependent ℝ (columns (fderiv ℝ F y) b) := (hv hy).2
  have hr (y : E 2) (hy : y ∈ V) :
      LinearMap.range (frame (hb' y hy)).toLinearMap = P (e.symm y) :=
    (frame_range (h y (hvt hy)).2.1 (hb' y hy)).trans (h y (hvt hy)).2.2.symm
  have hcont (y : E 2) (hy : y ∈ V) (z : E 2) : ContinuousAt (normalMap F b) (y,z) :=
    (normalMap_smooth (h y (hvt hy)).1 (hb' y hy) z).continuousAt
  let U := e.symm '' V
  have huo : IsOpen U := e.symm.isOpen_image_of_subset_source hvo hvt
  have hxu : a ∈ U := ⟨e a,hx',e.left_inv hx⟩
  have hu (s : U) : s.val ∈ e.source ∧ e s ∈ V := by
    obtain ⟨s,hs⟩ := s
    obtain ⟨t,ht,rfl⟩ := hs
    exact ⟨e.map_target (hvt ht), (e.right_inv (hvt ht)).symm ▸ ht⟩
  constructor
  · let N (s : U) := frame (hb' _ (hu s).2)
    refine ⟨U,huo,hxu,N,?_,?_⟩
    · apply continuous_iff_continuousAt.mpr
      intro p
      have h₁ : ContinuousAt (fun q : U × E 2 => e q.1.val) p :=
        (e.continuousAt (hu p.1).1).comp (x := p) (f := fun r : U × E 2 => r.1.val)
          continuous_fst.subtypeVal.continuousAt
      exact (hcont _ (hu p.1).2 p.2).comp (x := p) (f := fun r : U × E 2 => (e r.1.val,r.2))
        (h₁.prodMk continuous_snd.continuousAt)
    · intro y
      exact (hr _ (hu y).2).trans (congrArg P (e.left_inv (hu y).1))
  · let B := Metric.ball (0 : E 2) ρ
    let D := V ×ˢ B
    have hd : IsOpen D := hvo.prod Metric.isOpen_ball
    have hd' : D ⊆ c.source :=
      fun _ hp => hw ⟨(hv hp.1).1.1,hρ' hp.2⟩
    let g : D → Total P := fun p =>
      ⟨(e.symm p.val.1,normalMap F b p.val), by
        rw [← hr _ p.property.1]
        exact ⟨p.val.2,rfl⟩⟩
    have hg : Continuous g := by
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro p
      exact ((e.continuousAt_symm (hvt p.property.1)).comp (x := p)
        (f := fun r : D => r.val.1) continuous_subtypeVal.fst.continuousAt).prodMk
        ((hcont _ p.property.1 p.val.2).comp (x := p) (f := Subtype.val)
          continuous_subtypeVal.continuousAt)
    let R : Set (Total P) := {p | p.val.1 ∈ U ∧ ‖p.val.2‖ < ρ}
    have hro : IsOpen R := (huo.preimage continuous_subtypeVal.fst).inter
      (isOpen_lt continuous_subtypeVal.snd.norm continuous_const)
    have hs : R ⊆ Set.range g := by
      rintro ⟨⟨s,z⟩,hz⟩ ⟨hs,hz'⟩
      change s ∈ U at hs
      obtain ⟨y,hy,rfl⟩ := hs
      change z ∈ P (e.symm y) at hz
      rw [← hr y hy] at hz
      obtain ⟨w,hw⟩ := hz
      change frame (hb' y hy) w = z at hw
      have hw' : w ∈ B := by
        change ‖z‖ < ρ at hz'
        rw [← hw,LinearIsometry.norm_map] at hz'
        simpa only [B,Metric.mem_ball,dist_zero_right] using hz'
      exact ⟨⟨(y,w),hy,hw'⟩,Subtype.ext (Prod.ext rfl hw)⟩
    refine ⟨R,⟨hxu,by simpa [zeroSection]⟩,patch_of_param hro hd g hg hs c hd' ?_⟩
    intro p
    rw [he]
    rfl

theorem regular_global [CompactSpace A] (hf : Continuous f) (hi : Function.Injective f)
    (h : ∀ a : A, Regular P f a) :
    ∃ g : Total P → E 4, Topology.IsOpenEmbedding g ∧ ∀ a, g (zeroSection P a) = f a := by
  have hc : Continuous (totalMap P f) :=
    (hf.comp continuous_subtypeVal.fst).add continuous_subtypeVal.snd
  have he (a : A) : totalMap P f (zeroSection P a) = f a := add_zero _
  have hinj : Function.Injective (totalMap P f ∘ zeroSection P) := by
    rw [show totalMap P f ∘ zeroSection P = f from funext he]
    exact hi
  obtain ⟨g,hg,he'⟩ := globalize P hc hinj fun a => (regular_patch P f (h a)).2
  exact ⟨g,hg,fun a => (he' a).trans (he a)⟩

end TubeRadius
end TwoLink.External
