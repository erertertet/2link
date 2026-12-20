module

public import TwoLink.External.MorsePeakMotion
public import TwoLink.External.MorsePeakTrace
public import TwoLink.External.SardRegular

/-!
# A transverse pair after a smooth isotopy

Apply Sard's theorem to the normal coordinate of one tube along
the other circle. A small regular value is realized by a compactly
supported slide. Near the new core the scalar coordinate has been
translated by a constant, so the derivative criterion applies.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

namespace Curve.Tube

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold

variable {X : Type} [TopologicalSpace X] {T U : Tube X}

lemma Crosses.discrete (h : T.Crosses U) : IsDiscrete (T.trace ∩ U.trace) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  obtain ⟨e,hs,he⟩ := h p hp
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp he
  have hz (x : X) (hx : x ∈ W) (ht : x ∈ T.trace ∩ U.trace) : e x = (0,0) := by
    rw [show e x = _ from hW hx,T.scalar_core ht.1,U.scalar_core ht.2]
  refine ⟨e.source ∩ W,e.open_source.inter ho,?_⟩
  ext x
  constructor
  · rintro ⟨⟨hs',hx⟩,ht⟩
    exact e.injOn hs' hs ((hz _ hx ht).trans (hz _ hw hp).symm)
  rintro rfl
  exact ⟨⟨hs,hw⟩,hp⟩

lemma Crosses.finite [T2Space X] (h : T.Crosses U) : (T.trace ∩ U.trace).Finite :=
  (T.trace_compact.inter U.trace_compact).finite h.discrete

variable [ChartedSpace (E 2) X] [T2Space X]

lemma Transverse.finite [IsManifold (𝓡 2) ∞ X] (h : T.Transverse U)
    (hT : T.Smooth) (hU : U.Smooth) : (T.trace ∩ U.trace).Finite :=
  (h.crosses hT hU).finite


private lemma deriv_ne {f : ℝ → ℝ} {s : ℝ} (h : Surjective (fderiv ℝ f s)) :
    deriv f s ≠ 0 := by
  intro he
  change fderiv ℝ f s 1 = 0 at he
  obtain ⟨v,hv⟩ := h 1
  have h' : fderiv ℝ f s (v • (1:ℝ)) = 1 := by simpa using hv
  rw [map_smul,he,smul_zero] at h'
  exact zero_ne_one h'

theorem transverse_slide (hT : T.Smooth) (hU : U.Smooth) :
    ∃ (y : ℝ) (D : Slide y), T.Transverse (U.push (slide hU D 1)) := by
  let _ := connected_circle
  obtain ⟨a⟩ := (inferInstance : Nonempty (Sphere 1))
  let γ (t : ℝ) := T.core (rotate t a)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ := fun t =>
    (hT _).contMDiffAt.comp t ((rotate_local a t).contMDiffAt.prodMk contMDiffAt_const)
  let S := γ ⁻¹' range U.map
  let f := U.scalar ∘ γ
  have ho : IsOpen S := U.emb.isOpen_range.preimage hγ.continuous
  have hf : ContDiffOn ℝ ∞ f S := fun t ht =>
    (contMDiffAt_iff_contDiffAt.mp ((hU.scalar ht).comp t (hγ t))).contDiffWithinAt
  obtain ⟨V,hV,hopen,h₀⟩ := mem_nhds_iff.mp Slide.small
  obtain ⟨y,hy,hy'⟩ := (Sard.dense_regular ho hf).exists_mem_open hopen ⟨0,h₀⟩
  obtain ⟨D⟩ := hV hy'
  have hr : Sard.Regular f S y := hy
  let I := slide hU D 1
  have h₁ : (U.push I).Smooth := hU.push I
  refine ⟨y,D,Transverse.symm ?_ h₁ hT⟩
  rintro p ⟨hp,b,rfl⟩
  obtain ⟨t,rfl⟩ := rotate_surjective a b
  apply (transverse_iff h₁ hT hp).mpr
  obtain ⟨z,hz⟩ := hp
  rw [slide_core] at hz
  have he : U.map (z,y) = γ t := hz
  have hs : t ∈ S := ⟨(z,y),he⟩
  have hh : f t = y := by rw [show f t = U.scalar (γ t) from rfl,← he,scalar_map]
  have h₂ : ∀ᶠ w in 𝓝 (γ t), (U.push I).scalar w = U.scalar w-y := by
    rw [← he]
    exact slide_scalar hU D z
  have h₃ : (fun s => (U.push I).scalar (T.core (rotate s a))) =ᶠ[𝓝 t]
      fun s => f s-y := (hγ t).continuousAt.eventually h₂
  rw [h₃.deriv_eq,deriv_sub_const]
  exact deriv_ne (hr _ hs hh)

end Curve.Tube

namespace Morse.Passage

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Curve

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X] {f : X → ℝ} {c : ℝ}

theorem perturb (Y : Level 2 f c) {T U : Curve.Tube Y.Space} (hT : T.Smooth) (hU : U.Smooth) :
    ∃ I : Motion Y, (∀ x, I 0 x = x) ∧ SmoothMotion I ∧ SmoothReverse I ∧
      T.Transverse (U.push (I 1)) ∧ (T.trace ∩ (U.push (I 1)).trace).Finite := by
  obtain ⟨y,D,h⟩ := Tube.transverse_slide hT hU
  exact ⟨Tube.slide hU D,Tube.slide_zero hU D,
    fun z _ => Tube.shift_smooth hU D.smooth D.fixed z,
    fun z _ => Tube.shift_smooth hU D.reverse D.back_fixed z,
    h,h.finite hT (hU.push _)⟩

end Morse.Passage

end TwoLink.External
