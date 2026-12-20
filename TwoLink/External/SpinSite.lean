module

public import TwoLink.External.SpinGauge
public import TwoLink.External.MeridianSurgery

/-!
# One normal turn suffices at a meridian surgery site

The splitting of the normal coordinates can be chosen beforehand.
Changing the parametrization leaves the core and the whole tube fixed
as subsets of the ambient manifold.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External

open Set Function Manifold Ambient SurgerySpace FrameTube.Product
open scoped Manifold ContDiff

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

namespace SurgerySpace.Site

variable {V : Cobordism (Sphere 4)} (D : Site V 1 3) (e : E 4 ≃L[ℝ] E 2 × E 2)

def twisted : Site V 1 3 where
  t := neighborhood (p := 1) (q := 3) (n := 5) rfl ((Spin.gauge e).embedding D.smooth)
  smooth := (Spin.gauge e).embedding D.smooth
  dim := rfl
  small := by decide
  inside z := D.inside ((Spin.gauge e).twist z)

lemma twisted_map (x : Sphere 1) (v : E 4) :
    (D.twisted e).t.map (x,v) = D.t.map (x,e.symm (Spin.rotation x (e v).1,(e v).2)) :=
  rfl

lemma twisted_core (x : Sphere 1) : (D.twisted e).t.core x = D.t.core x :=
  congrArg D.t.map ((Spin.gauge e).core x)

lemma twisted_range : range (D.twisted e).t.map = range D.t.map := by
  change range (D.t.map ∘ (Spin.gauge e).twist) = _
  rw [range_comp,show range (Spin.gauge e).twist = univ from
    (Spin.gauge e).diffeo.surjective.range_eq,image_univ]

end SurgerySpace.Site

namespace Meridian.Trace.State

variable {m : ℕ} {L : TwoLink m} {M : Trace L} (S : M.State)

theorem compatible_or_twisted (D : Site S.V 1 3) (e : E 4 ≃L[ℝ] E 2 × E 2) :
    S.Compatible D ∨ S.Compatible (D.twisted e) :=
  Spin.matched_or_twisted e (S.frame.along (f := D.t.map)
    (IsSmoothEmbedding.contMDiff D.smooth) (D.t.map_interior D.inside)) D.smooth

end Meridian.Trace.State
end TwoLink.External
