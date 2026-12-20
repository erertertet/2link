module

public import TwoLink.External.CapEndsCollar
public import TwoLink.External.CapEndsTopology
import TwoLink.External.SingularHZero

/-!
# Capping both ends of a five-dimensional cobordism

The open collar extension retracts onto the compact region. Glue in two
copies of Euclidean space via disjoint transition maps and cover the
result by the old compact region and the two closed unit balls.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.CapEnds

open Set TopologicalSpace Topology Manifold Ambient Singular.Collar
open scoped ContDiff Manifold

local instance : Nonempty (Sphere 4) := ⟨SurgerySpace.pole 4⟩

variable (V : Cobordism (Sphere 4))

abbrev first := (bottom V).attach

abbrev second := (first V).lift (top V).attach (separate V)

abbrev closedSpace := (second V).W

def keep : body V → closedSpace V := (second V).keep ∘ (first V).keep

def cap : E 5 → closedSpace V := (second V).keep ∘ (first V).cap

theorem keep_open : IsOpenEmbedding (keep V) :=
  (second V).keep_open.comp (first V).keep_open

theorem cap_open : IsOpenEmbedding (cap V) :=
  (second V).keep_open.comp (first V).cap_open

theorem keep_local : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ (keep V) :=
  fun x => ((first V).keep_local x).comp (𝓡 5) (closedSpace V) ((second V).keep_local _)

theorem cap_local : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ (cap V) :=
  fun x => ((first V).cap_local x).comp (𝓡 5) (closedSpace V) ((second V).keep_local _)

theorem join (x : Sphere 4) (t : ℝ) (ht : t < 1) :
    ∃ h : V.incoming.c (x,t) ∈ body V,
      keep V ⟨V.incoming.c (x,t),h⟩ = cap V ((1-t)⁻¹ • x.val) :=
  ⟨(bottom V).mem (x,t),congrArg (second V).keep ((bottom V).join (x,t) ht)⟩

theorem outside (y : body V) (hy : y.val ∈ V.region) (z : E 5)
    (he : keep V y = cap V z) : 1 ≤ ‖z‖ := by
  obtain ⟨hx,rfl⟩ := (first V).glue.mp ((second V).keep_open.injective he)
  exact (bottom V).outside hy hx

theorem strict (y : body V) (hy : y.val ∈ interior V.region) (z : E 5)
    (he : keep V y = cap V z) : 1 < ‖z‖ := by
  obtain ⟨hx,rfl⟩ := (first V).glue.mp ((second V).keep_open.injective he)
  exact (bottom V).strict hy hx

theorem compact : CompactSpace (closedSpace V) := by
  let K : Set (body V) := range (into V)
  let B := Metric.closedBall (0 : E 5) 1
  have hK : IsCompact K := into_compact V
  have hB : IsCompact B := isCompact_closedBall _ _
  have h0 : (0 : E 5) ∈ B := Metric.mem_closedBall_self zero_le_one
  have h : keep V '' K ∪ (cap V '' B ∪ (second V).cap '' B) = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases (second V).cover_zero q with ⟨w,rfl⟩|rfl
    · rcases (first V).cover_zero w with ⟨x,rfl⟩|rfl
      · by_cases hr : x.val ∈ V.region
        · exact Or.inl ⟨x,⟨⟨x.val,hr⟩,rfl⟩,rfl⟩
        right
        rcases x.property with hi|hb|ht
        · exact (hr (interior_subset hi)).elim
        · obtain ⟨hs,hm⟩ := (bottom V).off hr hb
          exact Or.inl ⟨_,hm,congrArg (second V).keep ((first V).glue.mpr ⟨hs,rfl⟩).symm⟩
        · obtain ⟨hs,hm⟩ := (top V).off hr ht
          exact Or.inr ⟨_,hm,((first V).lift_glue _ (separate V) |>.mpr ⟨hs,rfl⟩).symm⟩
      · exact Or.inr (Or.inl ⟨_,h0,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,h0,rfl⟩)
  constructor
  rw [← h]
  exact (hK.image (keep_open V).continuous).union
    ((hB.image (cap_open V).continuous).union (hB.image (second V).cap_open.continuous))

theorem simple : SimplyConnectedSpace (closedSpace V) := by
  have : SimplyConnectedSpace (body V) := simplyConnected V
  have := (first V).simple
  exact (second V).simple

theorem h2 [Subsingleton (H₂ V.Space)] : Subsingleton (H₂ (closedSpace V)) := by
  have : Subsingleton (H₂ (body V)) :=
    (Singular.induced 2 (equivalence V)).injective.subsingleton
  have := (first V).h2
  exact (second V).h2

/-- A simply connected cobordism from S⁴ to itself with H₂ = 0 can
be capped off to a closed simply connected smooth 5-manifold with H₂ = 0.
The incoming cap has the specified extended radial parametrization. -/
def capped [Subsingleton (H₂ V.Space)] : Capped V where
  W := closedSpace V
  hausdorff := by have := V.hausdorff; infer_instance
  countable := by have := V.countable; infer_instance
  compact := compact V
  smooth := inferInstance
  simple := simple V
  h2 := h2 V
  O := body V
  region := subset_extended V
  keep := keep V
  cap := cap V
  keepOpen := keep_open V
  capOpen := cap_open V
  keepLocal := keep_local V
  capLocal := cap_local V
  join := join V
  outside := outside V
  strict := strict V

theorem exists_capped [Subsingleton (H₂ V.Space)] : Nonempty (Capped V) :=
  ⟨capped V⟩

end TwoLink.External.CapEnds
