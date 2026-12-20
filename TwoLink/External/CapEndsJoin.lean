module

public import TwoLink.External.CapEndsPolar

/-!
# Gluing a smooth cap

An attachment identifies an open piece of a 5-manifold with punctured
Euclidean space. A local lower bound on the radius at the frontier
ensures the extra point is Hausdorff separated from the original space.
Disjoint attachments can be carried out in succession.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.CapEnds

open Set Topology Manifold
open scoped Manifold ContDiff

structure Attachment (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] where
  e : OpenPartialHomeomorph X (E 5)
  target : ∀ z, z ∈ e.target ↔ z ≠ 0
  apart : ∀ x ∉ e.source, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ e.source → 1 ≤ ‖e y‖
  smooth : ContMDiffOn (𝓡 5) (𝓡 5) ∞ e e.source
  inverse : ContMDiffOn (𝓡 5) (𝓡 5) ∞ e.symm e.target

namespace Attachment

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  (A : Attachment X)

abbrev W := OpenJoin.Space A.e

def keep : X → A.W := OpenJoin.left A.e

def cap : E 5 → A.W := OpenJoin.right A.e

theorem keep_open : IsOpenEmbedding A.keep := OpenJoin.left_open A.e

theorem cap_open : IsOpenEmbedding A.cap := OpenJoin.right_open A.e

theorem glue {x : X} {z : E 5} :
    A.keep x = A.cap z ↔ x ∈ A.e.source ∧ A.e x = z := OpenJoin.left_eq_right A.e

theorem cover_zero (q : A.W) : (∃ x, q = A.keep x) ∨ q = A.cap 0 := by
  rcases OpenJoin.cover A.e q with ⟨x,rfl⟩|⟨z,rfl⟩
  · exact Or.inl ⟨x,rfl⟩
  by_cases h : z = 0
  · exact Or.inr (congrArg A.cap h)
  · exact Or.inl ⟨_,OpenJoin.glue_symm A.e ((A.target z).mpr h)⟩

instance nonempty : Nonempty A.W := ⟨A.cap 0⟩

instance hausdorff [T2Space X] : T2Space A.W := by
  apply OpenJoin.hausdorff
  intro x hx y hy
  have : y = 0 := by simpa [A.target] using hy
  subst y
  obtain ⟨U,hU,h⟩ := A.apart x hx
  refine ⟨U,hU,Metric.ball 0 1,Metric.ball_mem_nhds _ one_pos,?_⟩
  intro z hz hz'
  simpa [Metric.mem_ball] using h z hz hz'

variable [Nonempty X] [IsManifold (𝓡 5) ∞ X]

instance atlas : ChartedSpace (E 5) A.W :=
  OpenJoin.smoothCharts A.e (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _)

instance manifold : IsManifold (𝓡 5) ∞ A.W :=
  OpenJoin.manifold A.e _ _ A.smooth A.inverse

theorem keep_local : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ A.keep :=
  OpenJoin.left_local A.e (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _)
    A.smooth A.inverse

theorem cap_local : IsLocalDiffeomorph (𝓡 5) (𝓡 5) ∞ A.cap :=
  OpenJoin.right_local A.e (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _)
    A.smooth A.inverse

theorem back_smooth {q : A.W} (hq : q ∈ range A.keep) :
    ContMDiffAt (𝓡 5) (𝓡 5) ∞ (OpenJoin.oldChart A.e).symm q := by
  obtain ⟨x,rfl⟩ := hq
  apply (A.keep_local x).contMDiffAt_localInverse.congr_of_eventuallyEq
  filter_upwards [A.keep_open.isOpen_range.mem_nhds (mem_range_self x),
    (A.keep_local x).localInverse_eventuallyEq_right] with q hq h
  apply A.keep_open.injective
  exact (A.keep_open.toOpenPartialHomeomorph_right_inv _ hq).trans (Eq.symm h)


variable (B : Attachment X)

def liftChart : OpenPartialHomeomorph A.W (E 5) :=
  (OpenJoin.oldChart A.e).symm.trans B.e

omit [IsManifold (𝓡 5) ∞ X] in
theorem lift_source {q : A.W} :
    q ∈ (A.liftChart B).source ↔ ∃ x ∈ B.e.source, A.keep x = q := by
  have hr : (OpenJoin.oldChart A.e).target = range A.keep :=
    A.keep_open.toOpenPartialHomeomorph_target _
  change q ∈ (OpenJoin.oldChart A.e).target ∧
    (OpenJoin.oldChart A.e).symm q ∈ B.e.source ↔ _
  rw [hr]
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,by rwa [show (OpenJoin.oldChart A.e).symm (A.keep x) = x from
      A.keep_open.toOpenPartialHomeomorph_left_inv _] at hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_range_self x,by rwa [show (OpenJoin.oldChart A.e).symm (A.keep x) = x from
      A.keep_open.toOpenPartialHomeomorph_left_inv _]⟩

omit [IsManifold (𝓡 5) ∞ X] in
theorem lift_target (z : E 5) : z ∈ (A.liftChart B).target ↔ z ≠ 0 := by
  change z ∈ B.e.target ∧ B.e.symm z ∈ (OpenJoin.oldChart A.e).source ↔ _
  rw [B.target]
  exact and_iff_left (mem_univ _)

omit [IsManifold (𝓡 5) ∞ X] in
theorem lift_apply (x : X) : A.liftChart B (A.keep x) = B.e x :=
  congrArg B.e (A.keep_open.toOpenPartialHomeomorph_left_inv _)

omit [IsManifold (𝓡 5) ∞ X] in
theorem lift_apart (h : Disjoint A.e.source B.e.source)
    (q : A.W) (hsource : q ∉ (A.liftChart B).source) :
    ∃ U ∈ 𝓝 q, ∀ y ∈ U, y ∈ (A.liftChart B).source → 1 ≤ ‖A.liftChart B y‖ := by
  rcases A.cover_zero q with ⟨x,rfl⟩|rfl
  · obtain ⟨U,hU,h'⟩ := B.apart x fun hx => hsource ((A.lift_source B).mpr ⟨x,hx,rfl⟩)
    refine ⟨A.keep '' U,A.keep_open.isOpenMap.image_mem_nhds hU,?_⟩
    rintro _ ⟨y,hy,rfl⟩ hsource
    obtain ⟨z,hz,e⟩ := (A.lift_source B).mp hsource
    obtain rfl := A.keep_open.injective e
    rw [A.lift_apply]
    exact h' _ hy hz
  · refine ⟨range A.cap,A.cap_open.isOpen_range.mem_nhds (mem_range_self _),?_⟩
    rintro _ ⟨v,rfl⟩ hv
    obtain ⟨x,hx,e⟩ := (A.lift_source B).mp hv
    exact (Set.disjoint_left.mp h ((A.glue.mp e).1) hx).elim

def lift (h : Disjoint A.e.source B.e.source) : Attachment A.W where
  e := A.liftChart B
  target := A.lift_target B
  apart := A.lift_apart B h
  smooth := by
    intro q hq
    have hr : q ∈ range A.keep := by
      obtain ⟨x,_,hx⟩ := (A.lift_source B).mp hq
      exact ⟨x,hx⟩
    exact ((B.smooth.contMDiffAt (B.e.open_source.mem_nhds hq.2)).comp q
      (A.back_smooth hr)).contMDiffWithinAt
  inverse := by
    intro z hz
    exact ((A.keep_local.contMDiff _).comp z
      (B.inverse.contMDiffAt (B.e.open_target.mem_nhds hz.1))).contMDiffWithinAt

theorem lift_glue (h : Disjoint A.e.source B.e.source) {x : X} {z : E 5} :
    (A.lift B h).keep (A.keep x) = (A.lift B h).cap z ↔ x ∈ B.e.source ∧ B.e x = z := by
  rw [(A.lift B h).glue]
  change A.keep x ∈ (A.liftChart B).source ∧ A.liftChart B (A.keep x) = z ↔ _
  rw [A.lift_source,A.lift_apply]
  constructor
  · rintro ⟨⟨y,hy,e⟩,he⟩
    exact ⟨A.keep_open.injective e ▸ hy,he⟩
  · exact fun ⟨hx,e⟩ => ⟨⟨x,hx,rfl⟩,e⟩

end Attachment
end TwoLink.External.CapEnds
