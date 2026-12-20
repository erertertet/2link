module

public import TwoLink.External.MeridianHollow
public import TwoLink.External.HollowFrame
public import TwoLink.External.SurgeryConclusion

/-!
# The meridian extension on a framed cobordism

The closed fibres are allowed to change under surgery. As soon as
they are parametrized balls, the marking of the original trace gives
the homomorphism required by the exterior surgery argument.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open Set Metric Ambient SurgerySpace MeridianAttach

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m}

structure State (M : Trace L) where
  V : Cobordism (Sphere 4)
  k : ℕ
  frame : FrameTube.Product.StableOn (inside V.region) k
  f : C(V.Y,Y M.a)
  incoming : ∀ y : Sphere 4, f (V.incoming.c (y,0)) = M.f y.val
  outgoing : ∀ y : Sphere 4, f (V.outgoing.c (y,0)) ∉ range (center M.a)

variable {M : Trace L}

def Hole.state (D : M.Hole) : M.State where
  V := D.H.body
  k := 0
  frame := D.H.stable
  f := M.f
  incoming y := congrArg M.f (D.H.incoming_zero y)
  outgoing := D.rim_off

namespace State

variable (S : M.State)

def fibre (i : Fin m) : Set S.V.Y := {z | S.f z = center M.a i}

lemma disjoint : Pairwise fun i j => Disjoint (S.fibre i) (S.fibre j) := by
  intro i j hij
  refine disjoint_left.mpr fun z hi hj => hij ?_
  exact (disk_unique M.a (by simp : ‖(0:E 2)‖ < 1)
    ((show S.f z = center M.a i from hi).symm.trans hj)).1

lemma rim (i : Fin m) (y : Sphere 4) :
    S.V.incoming.c (y,0) ∈ S.fibre i ↔ y ∈ range (L.component i) := by
  change S.f _ = _ ↔ _
  rw [S.incoming,← M.fibre,M.boundary]

lemma no_top (i : Fin m) (y : Sphere 4) : S.V.outgoing.c (y,0) ∉ S.fibre i :=
  fun h => S.outgoing y ⟨i,Eq.symm h⟩

lemma compact (i : Fin m) : IsCompact (S.V.region ∩ S.fibre i) := by
  apply S.V.compact.inter_right
  have h := disk_closed M.a i (by norm_num : (0:ℝ) < 1)
  rw [closedBall_zero,image_singleton] at h
  exact h.preimage S.f.continuous

theorem finish (F : S.V.Filling (fromSphere L))
    (h : ∀ i, S.V.region ∩ S.fibre i ⊆ F.disk i '' closedBall 0 1) :
    Nonempty (InitialFilling L) := by
  have hc : ∀ p : F.Outside, S.f p.val.val ∉ range (center M.a) := by
    rintro p ⟨i,hi⟩
    obtain ⟨u,hu,he⟩ := h i ⟨p.val.property,hi.symm⟩
    exact p.property i u hu he
  let k : C(F.Outside,Off M.a) :=
    ⟨_,(S.f.continuous.comp continuous_subtypeVal.subtypeVal).subtype_mk hc⟩
  obtain ⟨φ,hφ⟩ := M.marked F.bottom k (fun y => S.incoming y.val)
  exact ⟨⟨M.x,S.V,F,S.k,S.frame,φ,MonoidHom.ext hφ⟩⟩

end State

lemma Hole.fibre (D : M.Hole) (i : Fin m) :
    D.state.fibre i = (M.P i).locus := Set.ext fun z => (M.fibre i z).symm

theorem start (hm : 2 ≤ m) (L : TwoLink m) :
    ∃ M : Trace L, Nonempty M.State := by
  obtain ⟨M⟩ := trace hm L
  obtain ⟨D⟩ := M.hole
  exact ⟨M,⟨D.state⟩⟩

end TwoLink.External.Meridian.Trace
