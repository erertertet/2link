module

public import TwoLink.External.FrameMove
public import TwoLink.External.FrameStable

/-!
# Preservation of stable frames on test spheres after surgery

A smooth sphere misses a parallel copy of the core of a product tube
of codimension three. Move that copy onto the core by a diffeomorphism
supported in the tube. A stable frame on the displaced map then pulls
back along the differential to a frame on the original sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

open GP.Direction in
lemma missing_value {K : Set S} {g : S → E 3}
    (hg : ∀ x ∈ K, ContMDiffAt (𝓡 2) (𝓡 3) ∞ g x) :
    ∃ v ∈ ball (0 : E 3) 1, ∀ x ∈ K, g x ≠ v := by
  let c := GP.Direction.chart
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun p : S => (c p).source) (fun p => (c p).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  have hd (p : S) : dimH ((g ∘ (c p).symm) '' localDomain K p) ≤ 2 := by
    have hf : DifferentiableOn ℝ (g ∘ (c p).symm) (localDomain K p) :=
      fun _ hu => ((local_smooth hg hu).differentiableAt (by simp)).differentiableWithinAt
    apply hf.dimH_image_le.trans
    apply (dimH_mono (subset_univ _)).trans
    rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace_fin]
    norm_num
  let Bad := ⋃ p : I, (g ∘ (c p).symm) '' localDomain K p
  have hh : Dense Badᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply lt_of_le_of_lt (b := 2)
    · unfold Bad
      rw [dimH_iUnion]
      exact iSup_le fun p => hd p
    · rw [finrank_euclideanSpace_fin]
      norm_num
  obtain ⟨v,hv,hb⟩ := hh.inter_open_nonempty _ isOpen_ball (nonempty_ball.mpr zero_lt_one)
  refine ⟨v,hv,fun x hx he => ?_⟩
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp (hI (mem_univ x))
  apply hb
  refine mem_iUnion.mpr ⟨⟨p,hp⟩,c p x,⟨(c p).map_source hx',?_⟩,?_⟩
  · simpa [c,(GP.Direction.chart p).left_inv hx'] using hx
  · simpa [c,(GP.Direction.chart p).left_inv hx'] using he

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
  [TopologicalSpace Z] [ChartedSpace (E 5) Z]

/-- Each smooth test sphere in the indicated set admits its own stable
frame along the sphere. No compatibility of frames is required. -/
def FramedOn (U : Set Y) : Prop :=
  ∀ f : S → Y, ContMDiff (𝓡 2) (𝓡 5) ∞ f → (∀ x, f x ∈ U) →
    ∃ k, Nonempty (Stable (𝓡 2) f k)

variable {U W : Set Y} {V : Set Z}

theorem FramedOn.mono (h : FramedOn U) (hW : W ⊆ U) : FramedOn W :=
  fun f hf hw => h f hf (fun x => hW (hw x))

theorem FramedOn.pull [IsManifold (𝓡 5) ∞ Y] [IsManifold (𝓡 5) ∞ Z] (h : FramedOn V)
    {g : Y → Z} (hm : MapsTo g U V)
    (hg : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ g y) : FramedOn U := by
  intro f hf hu
  have hl (x : S) := hg (f x) (hu x)
  obtain ⟨k,⟨T⟩⟩ := h (g ∘ f) (fun x => (hl x).contMDiffAt.comp x (hf x))
    (fun x => hm (hu x))
  exact ⟨k,⟨T.pull hf hl⟩⟩

open Displacement in
/-- In a product tube of normal dimension three, every test sphere
can be moved off the core by an ambient diffeomorphism. -/
theorem avoid_core [T2Space Y] {e : Domain → Y} (ho : Topology.IsOpenEmbedding e)
    (hd : IsLocalDiffeomorph model (𝓡 5) ∞ e) (hu : ∀ z, e z ∈ U)
    {f : S → Y} (hf : ContMDiff (𝓡 2) (𝓡 5) ∞ f) (hm : ∀ x, f x ∈ U) :
    ∃ A : Diffeomorph (𝓡 5) (𝓡 5) Y Y ∞,
      ∀ x, A (f x) ∈ U \ range (fun p : S => e (p,0)) := by
  let _ : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  let K := f ⁻¹' range e
  let g (x : S) := (invFun e (f x)).2
  have hg (x) (hx : x ∈ K) : ContMDiffAt (𝓡 2) (𝓡 3) ∞ g x :=
    ((inverse_smooth ho hd hx).comp x (hf x)).snd
  obtain ⟨v,hv,hmiss⟩ := missing_value hg
  obtain ⟨A,hA,hfix⟩ := translate hv
  let B := diffeo ho hd A hfix
  refine ⟨B.symm,fun x => ⟨shift_mapsTo ho A.symm hu (hm x),?_⟩⟩
  rintro ⟨p,hp⟩
  have he : shift e A (e (p,0)) = f x := (congrArg B hp).trans (B.apply_symm_apply _)
  rw [shift_apply ho] at he
  change e (p,A.map 0) = f x at he
  rw [hA] at he
  apply hmiss x ⟨_,he⟩
  unfold g
  rw [← he,leftInverse_invFun ho.injective]

theorem FramedOn.across_tube [T2Space Y] [IsManifold (𝓡 5) ∞ Y] {e : Domain → Y}
    (h : FramedOn (U \ range (fun p : S => e (p,0))))
    (ho : Topology.IsOpenEmbedding e) (hd : IsLocalDiffeomorph model (𝓡 5) ∞ e)
    (hu : ∀ z, e z ∈ U) : FramedOn U := by
  intro f hf hm
  obtain ⟨A,hA⟩ := avoid_core ho hd hu hf hm
  obtain ⟨k,⟨T⟩⟩ := h (A ∘ f) (A.contMDiff.comp hf) hA
  exact ⟨k,⟨T.pull hf (fun x => A.isLocalDiffeomorph (f x))⟩⟩

open Ambient in
theorem FramedOn.framable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Ambient.Link X m} {C : Cobordism X} (h : FramedOn (interior C.region))
    (F : C.Filling L) : F.Framable :=
  framable_of_stable F fun s => h (sphereMap s) s.smooth.contMDiff s.inside

end TwoLink.External.FrameTube
