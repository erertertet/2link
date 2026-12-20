module

public import TwoLink.External.SingularFinite
public import TwoLink.External.GPEnd
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Analysis.Convex.Contractible

/-!
# Finite homology of collared cobordisms

The smooth collar in the completion restricts to an open embedding
of the half-collar into the region. Contractible neighborhoods there
and in interior charts establish strong local contractibility.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Topology Filter Set Metric Ambient

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma basis_of_openEmbedding [StronglyLocallyContractibleSpace X] {f : X → Y}
    (hf : IsOpenEmbedding f) (x : X) :
    (𝓝 (f x)).HasBasis (fun s : Set Y => s ∈ 𝓝 (f x) ∧ ContractibleSpace s) id := by
  rw [hasBasis_self]
  intro U hu
  obtain ⟨V,⟨hv,cv⟩,h⟩ := (contractible_basis x).mem_iff.mp
    (hf.continuous.continuousAt.preimage_mem_nhds hu)
  exact ⟨f '' V,hf.image_mem_nhds.mpr hv,
    (hf.toIsEmbedding.homeomorphImage V).contractibleSpace_iff.mp cv,image_subset_iff.mpr h⟩

lemma locally_convex {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F}
    (h : Convex ℝ S) : StronglyLocallyContractibleSpace S := by
  apply StronglyLocallyContractibleSpace.of_bases
    (fun x : S => IsInducing.subtypeVal.basis_nhds (x:=x) nhds_basis_ball)
  intro x r hr
  apply (IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace_iff.mpr
  change ContractibleSpace ↥(Subtype.val '' (Subtype.val ⁻¹' ball x.val r : Set S))
  rw [Subtype.image_preimage_coe]
  exact (h.inter (convex_ball _ _)).contractibleSpace ⟨x.val,x.property,mem_ball_self hr⟩

theorem locally_charted (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F X] : StronglyLocallyContractibleSpace X := by
  let : StronglyLocallyContractibleSpace F :=
    .of_bases (fun _ => nhds_basis_ball)
      (fun x r hr => (convex_ball _ _).contractibleSpace ⟨x,mem_ball_self hr⟩)
  constructor
  intro x
  let e := chartAt F x
  let := e.open_target.stronglyLocallyContractibleSpace
  let := e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace
  exact basis_of_openEmbedding e.open_source.isOpenEmbedding_subtypeVal
    (⟨x,mem_chart_source F x⟩ : e.source)

variable [ChartedSpace (E 4) X]

theorem locally_cobordism (V : Cobordism X) : StronglyLocallyContractibleSpace V.Space := by
  let := locally_charted (X := V.Y) (E 5)
  let := locally_charted (X := X) (E 4)
  let := locally_convex (convex_Ici (𝕜 := ℝ) (0:ℝ))
  let := isOpen_univ.stronglyLocallyContractibleSpace (X := X)
  constructor
  intro x
  by_cases h : x.val ∈ interior V.region
  · let := (isOpen_interior (s := V.region)).stronglyLocallyContractibleSpace
    have ho := IsOpenEmbedding.inclusion (interior_subset (s := V.region))
      (isOpen_interior.preimage continuous_subtypeVal)
    exact basis_of_openEmbedding ho ⟨x.val,h⟩
  have hc (c : EndCollar X V.region) (a : X) (ha : c.c (a,0) = x.val) :
      (𝓝 x).HasBasis (fun s : Set V.Space => s ∈ 𝓝 x ∧ ContractibleSpace s) id := by
    have he : c.c ⁻¹' V.region = (univ ×ˢ Ici (0:ℝ)) := by
      ext ⟨p,t⟩
      exact (c.inside p t).trans ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
    let e := (Homeomorph.setCongr he).trans (Homeomorph.Set.prod _ _)
    let := e.isOpenEmbedding.stronglyLocallyContractibleSpace
    let q : c.c ⁻¹' V.region := ⟨(a,0),(c.inside a 0).mpr le_rfl⟩
    have hx : V.region.restrictPreimage c.c q = x := Subtype.ext ha
    rw [← hx]
    exact basis_of_openEmbedding ((External.GP.collar_open c).restrictPreimage V.region) q
  have hf : x.val ∈ frontier V.region := ⟨subset_closure x.property,h⟩
  rw [V.boundary] at hf
  rcases hf with ⟨a,ha⟩|⟨a,ha⟩
  · exact hc V.incoming a ha
  exact hc V.outgoing a ha

theorem finite_cobordism (V : Cobordism X) (n : ℕ) : Module.Finite ℤ (H n V.Space) := by
  let := V.hausdorff
  let := isCompact_iff_compactSpace.mp V.compact
  let := locally_cobordism V
  exact finite_homology StronglyLocallyContractibleSpace.locallyContractible n

end TwoLink.Singular
