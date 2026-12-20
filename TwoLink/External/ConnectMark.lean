module

public import TwoLink.External.MeridianTrace
public import TwoLink.External.MeridianDeform

/-!
# The boundary marking surjects on the punctured target group

The map of the link complement retracts to a classifier of the
prime projection. The deformation of the punctured disks identifies
the induced fundamental groups before and after retraction.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open scoped Topology
open Set Function Metric SurgerySpace MeridianAttach TwoLink.Algebra

namespace Connect

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma map_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (u : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x u =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x u) := by
  rcases u with ⟨⟨q⟩⟩
  rfl

lemma map_id (x : X) (u : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x u = u := by
  rcases u with ⟨⟨q⟩⟩
  rfl

lemma map_injective (f : C(X,Y)) (g : C(Y,X))
    (H : (ContinuousMap.id X).Homotopy (g.comp f)) (x : X) :
    Injective (FundamentalGroup.map f x) := by
  intro u v h
  have he : FundamentalGroup.map (g.comp f) x u = FundamentalGroup.map (g.comp f) x v := by
    rw [map_comp,map_comp,h]
  rw [← carry_homotopy H,← carry_homotopy H] at he
  have hh := (carry (H.evalAt x)).injective he
  rwa [map_id,map_id] at hh

lemma homotopy_surjective {f g : C(X,Y)} (h : f.Homotopic g) (x : X)
    (hs : Surjective (FundamentalGroup.map g x)) : Surjective (FundamentalGroup.map f x) := by
  obtain ⟨H⟩ := h
  intro v
  obtain ⟨u,hu⟩ := hs (carry (H.evalAt x) v)
  exact ⟨u,(carry (H.evalAt x)).injective ((carry_homotopy H u).trans hu)⟩

end Connect

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}

namespace Classifier

lemma surjective (D : Classifier T x) : Surjective (FundamentalGroup.map D.c x) := by
  intro v
  obtain ⟨u,hu⟩ := primeProjection_surjective _ (D.e v)
  exact ⟨u,D.e.injective ((D.realizes u).trans hu)⟩

namespace Boundary

variable {D : Classifier T x} (F : D.Boundary)

theorem onto (j : C(L.Complement,Off D.a)) (hj : ∀ y, (j y).val = F.f y.val) :
    Surjective (FundamentalGroup.map j x) := by
  have h : ((retract D.a).comp j).Homotopic D.c := by
    obtain ⟨g,hg,he⟩ := F.homotopy
    have he' : (retract D.a).comp j = g := ContinuousMap.ext fun y =>
      (congrArg (retract D.a) (show j y = ⟨F.f y.val,F.off y⟩ from Subtype.ext (hj y))).trans
        (he y)
    exact he' ▸ hg
  have hs := Connect.homotopy_surjective h x D.surjective
  intro v
  obtain ⟨u,hu⟩ := hs (FundamentalGroup.map (retract D.a) (j x) v)
  rw [Connect.map_comp] at hu
  exact ⟨u,Connect.map_injective _ _ (deformation D.a) _ hu⟩

end Boundary
end Classifier

namespace Trace

/-- Data about the original radial extension retained during joining
of the zero components. -/
structure Marked (M : Trace L) : Prop where
  onto : Surjective (FundamentalGroup.map (M.mapOff.comp M.inclusion) M.x)
  radial : ∀ y : Sphere 4, ∀ r : ℝ, 3/4 < r → M.f (r • y.val) = M.f y.val

end Trace
theorem marked_trace_of_smooth (hm : 2 ≤ m) {T : ProductTube L} (h : Smooth T) : ∃ M : Trace L, M.Marked ∧ M.T = T := by
  obtain ⟨x⟩ := complement_nonempty hm L
  obtain ⟨D,F,⟨G⟩⟩ := extension T x hm
  obtain ⟨J⟩ := G.adjust h
  choose P he hu hf hv hk using J.regular_level h
  refine ⟨⟨x,T,h,P,hk,?_,?_,?_,D.a,J.f,hf,?_,?_⟩,?_,rfl⟩
  · intro i j hij
    exact disjoint_left.mpr fun z hi hj => hij (G.domain_unique (hu _ hi) (hu _ hj))
  · intro i z _
    rw [he]
    exact J.small _ _
  · intro i z hz v hw
    rw [he,← J.collar i hz.le hw]
    exact ⟨fun h => ⟨hu i h.1,h.2⟩,fun h => ⟨hv i z h.1 hz,h.2⟩⟩
  · intro i z hz
    rw [he]
    exact J.eval _ _ (hu _ hz)
  · intro Z _ j k h
    exact F.marking j k (fun y => (h y).trans (J.boundary y.val))
  constructor
  · exact F.onto _ (fun y => J.boundary y.val)
  exact fun y r hr => (J.ray y hr.le).trans (J.boundary y).symm

theorem marked_trace (hm : 2 ≤ m) (L : TwoLink m) : ∃ M : Trace L, M.Marked := by
  obtain ⟨T,h⟩ := smoothProductTube hm L
  obtain ⟨M,hM,_⟩ := marked_trace_of_smooth hm (T := T)
    ⟨h,fun i => T.smoothInv i (h i)⟩
  exact ⟨M,hM⟩

end TwoLink.External.Meridian
