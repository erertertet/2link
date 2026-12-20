module

public import TwoLink.External.SurgeryCollar
public import TwoLink.External.SurgeryDomain
public import TwoLink.External.SurgeryMark
public import TwoLink.External.SphereNull

/-!
# A marked smooth cobordism after framed surgery

Use the actual modified region, the restricted collars on both ends,
and the extension of the original marking. The simplicity hypothesis
in the general construction is proved here for surgery on two-spheres.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set TopologicalSpace Manifold Ambient
open scoped Manifold ContDiff

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

/-- Interior surgery data in a five-dimensional cobordism. -/
structure Site (V : Cobordism (Sphere 4)) (p q : ℕ) where
  t : Tube V.Y p q
  smooth : t.Smooth 5
  dim : p + q + 1 = 5
  small : p < 4
  inside : ∀ z, t.map z ∈ V.region

namespace Site

variable {V : Cobordism (Sphere 4)} {p q : ℕ} (D : Site V p q)

instance atlas : ChartedSpace (E 5) D.t.Result := D.t.atlas D.dim

instance manifold : IsManifold (𝓡 5) ∞ D.t.Result := D.t.manifold D.smooth D.dim

lemma incoming_frontier (V : Cobordism (Sphere 4)) (x : Sphere 4) :
    V.incoming.c (x,0) ∈ frontier V.region := by
  rw [V.boundary]
  exact .inl ⟨x,rfl⟩

lemma outgoing_frontier (V : Cobordism (Sphere 4)) (x : Sphere 4) :
    V.outgoing.c (x,0) ∈ frontier V.region := by
  rw [V.boundary]
  exact .inr ⟨x,rfl⟩

def left : D.t.Collar V.incoming :=
  Classical.choice (D.t.collar D.smooth D.dim V.incoming D.inside (incoming_frontier V))

def right : D.t.Collar V.outgoing :=
  Classical.choice (D.t.collar D.smooth D.dim V.outgoing D.inside (outgoing_frontier V))

theorem ends : frontier (D.t.region V.region) =
    range (fun x => D.left.dst.c (x,0)) ∪ range (fun x => D.right.dst.c (x,0)) := by
  rw [D.t.frontier_eq D.inside,V.boundary,image_union,← range_comp,← range_comp]
  congr 1
  · exact congrArg range (funext fun x => (D.left.zero x).symm)
  exact congrArg range (funext fun x => (D.right.zero x).symm)

theorem mark_exists :
    ∃ k : C(↥(D.t.region V.region),Sphere 4),
      (∀ x, k (D.left.dst.endMap x) = x) ∧ (∀ x, k (D.right.dst.endMap x) = x) := by
  obtain ⟨k,hk⟩ := D.t.extend_map D.inside V.mark (sphere_null D.small _)
  refine ⟨k,fun x => ?_,fun x => ?_⟩
  · exact (hk (V.incoming.endMap x) (D.left.dst.endMap x) (incoming_frontier V x)
      (D.left.zero x).symm).trans (V.left x)
  exact (hk (V.outgoing.endMap x) (D.right.dst.endMap x) (outgoing_frontier V x)
    (D.right.zero x).symm).trans (V.right x)

abbrev Simple := SimplyConnectedSpace ↥(D.t.region V.region)

def body (h : D.Simple) : Cobordism (Sphere 4) where
  Y := D.t.Result
  hausdorff := inferInstance
  countable := inferInstance
  smooth := D.manifold
  region := D.t.region V.region
  compact := D.t.compact D.inside V.compact
  simple := h
  incoming := D.left.dst
  outgoing := D.right.dst
  separate := D.left.disjoint D.right V.separate
  boundary := D.ends
  mark := D.mark_exists.choose
  left := D.mark_exists.choose_spec.1
  right := D.mark_exists.choose_spec.2

theorem simple (D : Site V 2 2) : D.Simple := by
  have := V.simple
  exact (D.t.regionDomain D.inside).simple_of_base le_rfl le_rfl

/-- The old and new regions are related by the same polar exchange
as the ambient open manifolds. -/
def regionDomain (h : D.Simple) : Domain D.t V.Space (D.body h).Space :=
  D.t.regionDomain D.inside

end Site
end TwoLink.External.SurgerySpace
