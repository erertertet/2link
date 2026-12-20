module

public import TwoLink.External.FibreUniform
public import TwoLink.External.FibreEquator

/-!
# Lifting a solid torus to the five-dimensional surgery tube

The two meridian directions are compressed to the chosen common
radius. The other two directions keep exactly the original angular
parametrization, including its framing.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Filter Set Function Manifold Ambient Topology Metric SurgerySpace PlanePair MeridianAttach
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

namespace PlanePair

def squeeze (r : ℝ) := OpenPartialHomeomorph.univBall (0 : E 2) r

lemma squeeze_mem {r : ℝ} (hr : 0 < r) (v : E 2) : squeeze r v ∈ ball 0 r := by
  rw [← OpenPartialHomeomorph.univBall_target 0 hr]
  exact (squeeze r).map_source (by simp [squeeze])

@[simp] lemma squeeze_zero (r : ℝ) : squeeze r 0 = 0 :=
  OpenPartialHomeomorph.univBall_apply_zero _ _

lemma squeeze_left (r : ℝ) (v : E 2) : (squeeze r).symm (squeeze r v) = v :=
  (squeeze r).left_inv (by simp [squeeze])

lemma squeeze_smooth (r : ℝ) : ContDiff ℝ ∞ (squeeze r) :=
  OpenPartialHomeomorph.contDiff_univBall

lemma squeeze_inverse {r : ℝ} {v : E 2} (hv : v ∈ ball 0 r) :
    ContDiffAt ℝ ∞ (squeeze r).symm v :=
  OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds hv)

end PlanePair

namespace FibreBody.Site

variable {B : FibreBody} (P : B.Site) (r : ℝ)

def lift (z : Patch 1 3) : B.X × E 2 :=
  (P.t.map (z.1,along z.2),squeeze r (normal z.2))

lemma lift_plane (z : Patch 1 1) : P.lift r (plane z) = (P.t.map z,0) := by
  simp [lift,plane]

lemma lift_mem (hr : 0 < r) (z : Patch 1 3) :
    P.lift r z ∈ closure (range P.t.map) ×ˢ ball (0:E 2) r :=
  ⟨subset_closure (mem_range_self _),squeeze_mem hr _⟩

lemma lift_smooth : ContMDiff (Model 1 3) thickModel ∞ (P.lift r) := by
  have hu : ContMDiff (Model 1 3) (Model 1 1) ∞
      (fun z : Patch 1 3 => (z.1,along z.2)) :=
    contMDiff_fst.prodMk (along.contDiff.contMDiff.comp contMDiff_snd)
  exact ((IsSmoothEmbedding.contMDiff P.smooth).comp hu).prodMk
    ((squeeze_smooth r).contMDiff.comp (normal.contDiff.contMDiff.comp contMDiff_snd))

def undo (q : B.X × E 2) : Patch 1 3 :=
  ((P.t.coord.symm q.1).1,pack ((P.t.coord.symm q.1).2,(squeeze r).symm q.2))

lemma undo_left : LeftInverse (P.undo r) (P.lift r) := by
  intro z
  simp only [undo,lift,P.t.coord_left,squeeze_left,parts]

lemma undo_smooth (hr : 0 < r) (z : Patch 1 3) :
    ContMDiffAt thickModel (Model 1 3) ∞ (P.undo r) (P.lift r z) := by
  have hn : (P.lift r z).1 ∈ range P.t.map := mem_range_self _
  have hv : ContMDiffAt (𝓡 3) (Model 1 1) ∞ P.t.coord.symm (P.lift r z).1 := by
    refine (ContMDiffAt.iff_comp_isImmersionAt
      ((IsSmoothEmbedding.isImmersion P.smooth).isImmersionAt _)).mpr ⟨?_,?_⟩
    · exact P.t.coord.symm.continuousAt (by rwa [OpenPartialHomeomorph.symm_source,P.t.coord_target])
    apply (contMDiffAt_id (I := 𝓡 3) (n := ∞)).congr_of_eventuallyEq
    filter_upwards [P.t.emb.isOpen_range.mem_nhds hn] with q hq
    exact P.t.coord_right hq
  have hb := (hv.comp (P.lift r z) (f := Prod.fst) (I := thickModel) contMDiffAt_fst)
  have hc : ContMDiffAt thickModel (𝓡 2) ∞
      (fun q : B.X × E 2 => (squeeze r).symm q.2) (P.lift r z) :=
    (squeeze_inverse (P.lift_mem r hr z).2).contMDiffAt.comp _ contMDiffAt_snd
  exact hb.fst.prodMk (pack.contDiff.contDiffAt.contMDiffAt.comp _ (hb.snd.prodMk_space hc))

lemma lift_deriv (hr : 0 < r) (z : Patch 1 3) :
    Injective (mfderiv (Model 1 3) thickModel (P.lift r) z) := by
  have h : IsDiffImmersionAt (Model 1 3) thickModel (P.lift r) z := by
    apply IsDiffImmersionAt.of_comp ((P.lift_smooth r z).mdifferentiableAt (by simp))
      ((P.undo_smooth r hr z).mdifferentiableAt (by simp))
    have hi : IsDiffImmersionAt (Model 1 3) (Model 1 3) id z := by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_id]
      exact injective_id
    exact hi.congr (Eventually.of_forall (P.undo_left r))
  exact h.mfderiv_injective

end FibreBody.Site

namespace Meridian.Trace.State.Sheet

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} {A : S.Sheet i B} (P : B.Site) (Q : A.Product (closure (range P.t.map)))

abbrev ambientMap := Q.g ∘ P.lift Q.r

lemma ambient_smooth : ContMDiff (Model 1 3) (𝓡 5) ∞ (ambientMap P Q) :=
  fun z => (Q.smooth _ (P.lift_mem Q.r Q.pos z)).contMDiffAt.comp z (P.lift_smooth Q.r z)

lemma ambient_injective : Injective (ambientMap P Q) :=
  fun x y h => (P.undo_left Q.r).injective (Q.inj
    (P.lift_mem Q.r Q.pos x) (P.lift_mem Q.r Q.pos y) h)

theorem ambient_embedding : IsSmoothEmbedding (Model 1 3) (𝓡 5) ∞ (ambientMap P Q) := by
  have hs := ambient_smooth P Q
  have him : IsImmersion (Model 1 3) (𝓡 5) ∞ (ambientMap P Q) := by
    apply immersion_of_pointwise
    intro z
    refine FrameTube.immersion (m := 1) (Eventually.of_forall hs) ?_
    have ht := Q.smooth _ (P.lift_mem Q.r Q.pos z)
    rw [ambientMap,mfderiv_comp z (ht.contMDiffAt.mdifferentiableAt (by simp))
      ((P.lift_smooth Q.r z).mdifferentiableAt (by simp))]
    exact (ht.mfderiv_injective (by simp)).comp (P.lift_deriv Q.r Q.pos z)
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous
    (ambient_injective P Q) (FrameTube.open_map (m := 1) him)
  exact ⟨him,he.isEmbedding⟩

def ambientSite : Site S.V 1 3 where
  t := neighborhood (p := 1) (q := 3) (n := 5) rfl (ambient_embedding P Q)
  smooth := ambient_embedding P Q
  dim := rfl
  small := by decide
  inside z := interior_subset (Q.into _ (P.lift_mem Q.r Q.pos z))

lemma ambient_plane (z : Patch 1 1) :
    (ambientSite P Q).t.map (plane z) = A.e (P.t.map z) := by
  change Q.g (P.lift Q.r (plane z)) = _
  rw [P.lift_plane,Q.center]

lemma ambient_meridian (z : Patch 1 3) :
    S.f ((ambientSite P Q).t.map z) = disk M.a i (squeeze Q.r (PlanePair.normal z.2)) :=
  Q.value _ (P.lift_mem Q.r Q.pos z)

end Meridian.Trace.State.Sheet
end TwoLink.External
