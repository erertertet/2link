module

public import TwoLink.External.RegularLevel
public import TwoLink.External.RelativeSmooth

/-!
# Normal frames along a compact part of a regular level

A scalar or vector-valued defining function gives a normalized
normal frame by choosing smooth right inverses to its derivative.
The right inverse condition is affine, so local choices from the
product charts combine by a smooth partition of unity.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel

open scoped ContDiff Manifold Topology
open Function Set Filter Manifold

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : RegularLevel A B D)

def locus : Set A := {x ∈ P.U | P.g x = 0}

theorem range_incl : range P.incl = P.locus := by
  ext x
  exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

lemma smooth_at {x : A} (hx : x ∈ P.locus) : ContDiffAt ℝ ∞ P.g x :=
  P.smooth.contDiffAt (P.opened.mem_nhds hx.1)

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]

lemma local_frame {x : A} (hx : x ∈ P.locus) :
    ∃ U ∈ 𝓝 x, ∃ q : A → B →L[ℝ] A, ContDiffOn ℝ ∞ q U ∧
      ∀ y ∈ U, ∀ v, fderiv ℝ P.g y (q y v) = v := by
  obtain ⟨e,he,hx',hu,hs,hi⟩ := Sard.product_chart P.opened P.smooth hx.1
    (P.regular x hx.1 hx.2) P.dim
  let q (y : A) := (fderiv ℝ e.symm (e y)).comp (ContinuousLinearMap.inl ℝ B D)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e.symm) e.target :=
    hi.fderiv_of_isOpen e.open_target (by simp)
  refine ⟨e.source,e.open_source.mem_nhds hx',q,
    (hd.comp hs (fun _ h => e.map_source h)).clm_comp contDiffOn_const,?_⟩
  intro y hy v
  have ht := e.map_source hy
  have hc : P.g ∘ e.symm =ᶠ[𝓝 (e y)] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact (he _).symm.trans (congrArg Prod.fst (e.right_inv hz))
  have h1 := (P.smooth.contDiffAt (P.opened.mem_nhds (hu (e.map_target ht)))).differentiableAt
    (by simp)
  have h2 := (hi.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)
  have h := hc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ h1 h2,e.left_inv hy,fderiv_fst] at h
  exact DFunLike.congr_fun h (v,0)

theorem normal_frame {K : Set A} (hk : IsCompact K) (hs : K ⊆ P.locus) :
    ∃ q : A → B →L[ℝ] A, ContDiff ℝ ∞ q ∧ ∀ x ∈ K, ∀ v, fderiv ℝ P.g x (q x v) = v := by
  let C (x : A) := {L : B →L[ℝ] A | x ∈ K → ∀ v, fderiv ℝ P.g x (L v) = v}
  have hc (x : A) : Convex ℝ (C x) := by
    intro L hL M hM a b _ _ h hx v
    change fderiv ℝ P.g x (a • L v + b • M v) = v
    rw [map_add,map_smul,map_smul,hL hx,hM hx,← add_smul,h,one_smul]
  have hl (x : A) : ∃ U ∈ 𝓝 x, ∃ q : A → B →L[ℝ] A,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B →L[ℝ] A) ∞ q U ∧ ∀ z ∈ U, q z ∈ C z := by
    by_cases hx : x ∈ K
    · obtain ⟨U,hu,q,hq,he⟩ := P.local_frame (hs hx)
      exact ⟨U,hu,q,contMDiffOn_iff_contDiffOn.mpr hq,fun y hy _ => he y hy⟩
    exact ⟨Kᶜ,hk.isClosed.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
      fun _ hy he => (hy he).elim⟩
  obtain ⟨q,hq⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) (n := ⊤) hc hl
  exact ⟨q,contMDiff_iff_contDiff.mp q.contMDiff,fun x hx => hq x hx⟩

end TwoLink.External.RegularLevel
