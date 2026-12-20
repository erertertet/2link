module

public import TwoLink.External.FramePatch
public import TwoLink.External.FrameGlue

/-!
# Extension through a circle surgery

Restrict the old pulled-back frame to the complement of a closed
cylinder about the new core. The frame built on the new patch agrees
with it throughout the overlap. Gluing gives a stable frame on the
whole open region, with one additional trivial summand.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube.Transition

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold Product SurgerySpace

variable {k : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
    [TopologicalSpace Y] [ChartedSpace (E 5) Y]
    {U : TopologicalSpace.Opens X} {V : TopologicalSpace.Opens Y}

lemma basis_eq (R : StableOn U k) {x y : U} (h : x = y) (w : E (5+k)) :
    R.basis x w = R.basis y w := by
  subst y
  rfl

variable [IsManifold (𝓡 5) ∞ X] [IsManifold (𝓡 5) ∞ Y]
    {e : Old → X} {j : New → Y} {u : Y → X}

omit [IsManifold (𝓡 5) ∞ X] in
lemma patch_embedding (ho : Topology.IsOpenEmbedding j)
    (hl : IsLocalDiffeomorph (I 3 2) (𝓡 5) ∞ j) :
    IsSmoothEmbedding (I 3 2) (𝓡 5) ∞ j := by
  refine ⟨immersion_of_pointwise fun z => ?_,ho.isEmbedding⟩
  exact immersion (m := 3) (g := j) (Eventually.of_forall hl.contMDiff)
    ((hl z).mfderivToContinuousLinearEquiv (by simp)).injective

theorem circle_extension [T2Space Y] (R : StableOn U k)
    (he : IsSmoothEmbedding (I 1 4) (𝓡 5) ∞ e) (heU : ∀ p, e p ∈ U)
    (hfit : Matched (R.along he.contMDiff heU))
    (ho : Topology.IsOpenEmbedding j) (hl : IsLocalDiffeomorph (I 3 2) (𝓡 5) ∞ j)
    (hc : ∀ z : New, z.2 ≠ 0 → u (j z) = e (SurgerySpace.flip z))
    (hm : MapsTo u ((V : Set Y) \ range (fun p : Sphere 3 => j (p,0))) U)
    (hd : ∀ y ∉ range (fun p : Sphere 3 => j (p,0)), IsLocalDiffeomorphAt (𝓡 5) (𝓡 5) ∞ u y) :
    Nonempty (StableOn V (k+1)) := by
  let K := j '' ((univ : Set (Sphere 3)) ×ˢ closedBall (0 : E 2) 1)
  have hk : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image ho.continuous).isClosed
  let W : TopologicalSpace.Opens Y := ⟨(V : Set Y) \ K,V.isOpen.sdiff hk⟩
  have hw (y) (hy : y ∈ W) : y ∉ range (fun p : Sphere 3 => j (p,0)) := by
    rintro ⟨p,rfl⟩
    exact hy.2 ⟨(p,0),⟨mem_univ _,mem_closedBall_self zero_le_one⟩,rfl⟩
  have hU (y) (hy : y ∈ W) : u y ∈ U := hm ⟨hy.1,hw y hy⟩
  have hcov : (V : Set Y) ⊆ (W : Set Y) ∪ range j := by
    intro y hy
    by_cases h : y ∈ K
    · exact Or.inr (image_subset_range _ _ h)
    · exact Or.inl ⟨hy,h⟩
  obtain ⟨M,hs,hi,hmatch⟩ := extend_matrix he hfit
  have hj := patch_embedding ho hl
  apply StableOn.glue_pull (Plus.ofStable R).stable (patchFrame hj hs hi).stable
    ho.injective hl hU (fun y hy => hd y (hw y hy)) _ hcov
  intro z hz w
  have h₁ : 1 < ‖z.2‖ := by
    by_contra! h
    exact hz.2 ⟨z,⟨mem_univ _,by rwa [mem_closedBall,dist_zero_right]⟩,rfl⟩
  have h₂ : z.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h₁)
  have h₃ := (hd _ (hw _ hz)).contMDiffAt
  refine (stable_transfer hj hs hi (R.along he.contMDiff heU) he.contMDiff hc
    h₂ h₃ (hmatch z h₁.le) w).trans ?_
  exact basis_eq (Plus.ofStable R).stable
    (x := ⟨e (SurgerySpace.flip z),heU _⟩) (y := ⟨u (j z),hU _ hz⟩)
    (Subtype.ext (hc z h₂).symm) w

end TwoLink.External.FrameTube.Transition
