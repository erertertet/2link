module

public import TwoLink.External.MorseRimCollar

/-!
# A sheet induces a genuine two-sided collar

The ambient end collar and the link embedding show that the
prescribed boundary parametrization is immersive and injective.
The inverse function theorem supplies openness and smooth inverse.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State.Sheet

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Ambient FibreBody

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m} {B : FibreBody}
    (A : S.Sheet i B)

include A in
lemma rim_local (x : Sphere 2) :
    IsLocalDiffeomorphAt RimModel (𝓡 3) ∞ B.c (x,0) := by
  have hs : IsSmoothEmbedding RimModel ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞
      (Prod.map (L.component i) (id : ℝ → ℝ)) :=
    (L.smoothEmbedding i).prodMap IsSmoothEmbedding.id
  have hi := (S.V.incoming.smooth.isImmersion.isDiffImmersionAt (by simp)
    (Prod.map (L.component i) (id : ℝ → ℝ) (x,0))).comp
      (hs.isImmersion.isDiffImmersionAt (by simp) (x,(0:ℝ)))
  refine NormalForm.local_inverse ?_ ?_ (B.smooth x) ?_ ?_
  · simp [RimModel,ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · apply IsDiffImmersionAt.of_comp ((B.smooth x).self_of_nhds.mdifferentiableAt (by simp))
      ((A.smooth _ (B.rim_mem x)).self_of_nhds.mdifferentiableAt (by simp))
    apply hi.congr
    filter_upwards [continuousAt_snd.eventually A.rim] with q hq
    exact hq q.1
  · simp [Module.finrank_prod]

include A in
theorem collar : Nonempty B.Collar := by
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, IsLocalDiffeomorphAt RimModel (𝓡 3) ∞ B.c (x,t) := by
    have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set (Sphere 2)),
        IsLocalDiffeomorphAt RimModel (𝓡 3) ∞ B.c (x,t) := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      exact (continuous_swap.continuousAt (x := ((0:ℝ),x))).eventually
        (NormalForm.eventually_local (A.rim_local x))
    exact h.mono fun _ ht x => ht x (mem_univ _)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hl.and (A.rim.and B.side))
  refine ⟨⟨r,hr,?_,fun q hq => (hs hq.2).1 q.1,fun q hq => (hs hq.2).2.2 q.1⟩⟩
  rintro ⟨x,t⟩ hx ⟨y,u⟩ hy h
  have he := congrArg A.e h
  rw [(hs hx.2).2.1 x,(hs hy.2).2.1 y] at he
  have eq := S.V.incoming.smooth.isEmbedding.injective he
  have ht : t = u := congrArg Prod.snd eq
  exact Prod.ext ((L.smoothEmbedding i).isEmbedding.injective (congrArg Prod.fst eq)) ht

end TwoLink.External.Meridian.Trace.State.Sheet
