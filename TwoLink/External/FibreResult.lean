module

public import TwoLink.External.FibreInclude

/-!
# Exact realization of three-dimensional surgery

The new sheet has image the whole compact meridian fibre, including
any component disjoint from the boundary. All other sheets retain
their original domains and the same boundary parameters.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State.Sheet.Lift

open Set Filter Function Manifold Ambient Topology Metric SurgerySpace PlanePair
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} {A : S.Sheet i B} {P : B.Site}
  (J : A.Lift P) (h : S.Compatible J.D)

lemma transfer_fibre {j : Fin m} {z : S.V.Y} (ho : z ∈ J.D.t.old) :
    J.D.t.transfer z ∈ (J.state h).V.region ∩ (J.state h).fibre j ↔
      z ∈ S.V.region ∩ S.fibre j :=
  and_congr (J.D.t.transfer_mem J.D.inside ho) (J.tangent.transfer_iff h j ho)

lemma image :
    J.incl '' P.result.K = (J.state h).V.region ∩ (J.state h).fibre i := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases P.t.cover x with ⟨u,rfl⟩|⟨q,rfl⟩
    · have hu := (P.keep_mem u).mp hx
      rw [J.keep]
      exact (J.transfer_fibre h ((J.old hu).mpr u.property)).mpr (A.into hu)
    rw [J.insert]
    exact ⟨interior_subset (J.D.t.insert_interior _),
      (J.insert_iff h i _).mpr ⟨rfl,mem_range_self q⟩⟩
  intro hz
  rcases J.D.t.cover z with ⟨u,rfl⟩|⟨q,rfl⟩
  · rw [← J.D.t.transfer_val u] at hz
    have ha := (J.transfer_fibre h (j := i) u.property).mp hz
    rw [← A.image] at ha
    obtain ⟨x,hx,he⟩ := ha
    have h₀ : A.e x ∈ J.D.t.old := by rw [he];exact u.property
    have ho := (J.old hx).mp h₀
    exact ⟨P.t.transfer x,(P.t.transfer_mem P.mem ho).mpr hx,by
      rw [J.transfer ho,he,J.D.t.transfer_val]⟩
  obtain ⟨y,rfl⟩ := ((J.insert_iff h i q).mp hz.2).2
  exact ⟨P.t.insert y,interior_subset (P.insert_int y),J.insert y⟩

lemma rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x,
    J.incl (P.result.c (x,t)) = (J.state h).V.incoming.c (L.component i x,t) := by
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, B.c (x,t) ∈ P.t.old := by
    have hs : univ ×ˢ ({0} : Set ℝ) ⊆ _root_.interior (B.c ⁻¹' (P.t.old : Set B.X)) := by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      obtain rfl : t = 0 := ht
      exact mem_interior_iff_mem_nhds.mpr ((B.smooth x).self_of_nhds.continuousAt
        (P.t.old.isOpen.mem_nhds (P.rim_old x)))
    obtain ⟨U,V,_,ho,hU,hV,h'⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton isOpen_interior hs
    filter_upwards [ho.mem_nhds (hV (mem_singleton 0))] with t ht x
    exact interior_subset (s := B.c ⁻¹' (P.t.old : Set B.X))
      (h' (show (x,t) ∈ U ×ˢ V from ⟨hU (mem_univ _),ht⟩))
  have hw : ∀ᶠ t in 𝓝 (0:ℝ), |t| ≤ J.D.left.width :=
    continuous_abs.continuousAt.eventually (ge_mem_nhds (by simpa using J.D.left.positive))
  filter_upwards [hu,A.rim,hw] with t ht he hw' x
  rw [P.rim_eq,J.transfer (ht x),he]
  exact (J.D.left.near _ t hw').symm

def sheet : (J.state h).Sheet i P.result where
  e := J.incl
  smooth _ hx := (J.germ hx).smooth
  immersion _ hx := (J.germ hx).inj
  inj := J.injective
  image := J.image h
  interior := J.interior
  rim := J.rim h

variable {j : Fin m} {B' : FibreBody} (C : S.Sheet j B') (hj : j ≠ i)

include hj in
lemma other_old {x : B'.X} (hx : x ∈ B'.K) : C.e x ∈ J.D.t.old := J.old_other hj (C.into hx).2

include hj in
lemma other_germ {x : B'.X} (hx : x ∈ B'.K) :
    ImmersionGerm (𝓡 3) (𝓡 5) (J.D.t.transfer ∘ C.e) x :=
  (ImmersionGerm.chart (J.D.t.transfer_local J.D.smooth J.D.dim
    (J.other_old C hj hx))).compose ⟨C.smooth x hx,C.immersion _ hx⟩

include hj in
lemma other_image :
    (J.D.t.transfer ∘ C.e) '' B'.K = (J.state h).V.region ∩ (J.state h).fibre j := by
  rw [image_comp,C.image]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (J.transfer_fibre h (J.old_other hj hx.2)).mpr hx
  intro hz
  rcases J.D.t.cover z with ⟨u,rfl⟩|⟨q,rfl⟩
  · rw [← J.D.t.transfer_val u] at hz
    exact ⟨u.val,(J.transfer_fibre h u.property).mp hz,J.D.t.transfer_val _⟩
  exact (hj ((J.insert_iff h j q).mp hz.2).1).elim

def other : (J.state h).Sheet j B' where
  e := J.D.t.transfer ∘ C.e
  smooth _ hx := (J.other_germ C hj hx).smooth
  immersion _ hx := (J.other_germ C hj hx).inj
  inj := J.D.t.transfer_inj.comp C.inj (fun _ hx => J.other_old C hj hx)
  image := J.other_image h C hj
  interior := fun _ hx => (J.D.t.transfer_interior J.D.inside
    (J.other_old C hj (interior_subset hx))).mpr (C.interior hx)
  rim := by
    have hw : ∀ᶠ t in 𝓝 (0:ℝ), |t| ≤ J.D.left.width :=
      continuous_abs.continuousAt.eventually (ge_mem_nhds (by simpa using J.D.left.positive))
    filter_upwards [C.rim,hw] with t he hw' x
    exact (congrArg J.D.t.transfer (he x)).trans (J.D.left.near _ t hw').symm

end TwoLink.External.Meridian.Trace.State.Sheet.Lift
