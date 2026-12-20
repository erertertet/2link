module

public import TwoLink.External.SurgeryLoop
public import Mathlib.Topology.Homotopy.Product

/-!
# Traversing a free circle once

A map from the geometric unit circle is freely null-homotopic exactly
when its path around the circle, based at the chosen starting point,
is null relative to its endpoints. The reverse implication descends
each row of the path homotopy through the same quotient map.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Function Topology SurgerySpace
open scoped unitInterval
open Path.Homotopic.Quotient (mk_trans mk_refl trans_refl trans_assoc trans_symm)
open Path.Homotopic.Quotient renaming mk → pathClass

abbrev start : Sphere 1 := Winding.circle Winding.base

def around : Path start start := Winding.loop.map Winding.circle.continuous

lemma around_surjective : Surjective around := by
  intro x
  obtain ⟨u,hu,he⟩ := AddCircle.eq_coe_Ico (Winding.circle.symm x)
  refine ⟨⟨u,hu.1,hu.2.le⟩,?_⟩
  change Winding.circle (AddCircle.zsmulLoop 1 0 1 _) = x
  rw [AddCircle.zsmulLoop_apply,one_smul,mul_one,AddCircle.coe_zero,add_zero]
  exact (congrArg Winding.circle he).trans (Winding.circle.apply_symm_apply x)

variable {X : Type} [TopologicalSpace X] {x : X}

def free (p : Path x x) : C(Sphere 1,X) :=
  (Winding.descend p).comp Winding.circle.symm.toContinuousMap

lemma free_around (p : Path x x) (t) : free p (around t) = p t := by
  change Winding.descend p (Winding.circle.symm (Winding.circle (Winding.loop t))) = _
  rw [Winding.circle.symm_apply_apply,Winding.on_loop]

lemma free_start (p : Path x x) : free p start = x := by
  simpa using free_around p 0

def traverse (f : C(Sphere 1,X)) : Path (f start) (f start) := around.map f.continuous

lemma traverse_free (p : Path x x) :
    (traverse (free p)).cast (free_start p).symm (free_start p).symm = p :=
  Path.ext (funext (free_around p))

theorem traverse_null (f : C(Sphere 1,X)) :
    (∃ y, f.Homotopic (.const _ y)) ↔
      (traverse f).Homotopic (Path.refl (f start)) := by
  constructor
  · rintro ⟨y,⟨H⟩⟩
    apply Path.Homotopic.Quotient.eq.mp
    have h := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H around)
    have h' : around.map (ContinuousMap.const (Sphere 1) y).continuous =
        Path.refl ((ContinuousMap.const (Sphere 1) y) start) := by
      apply Path.ext
      rfl
    rw [h',mk_trans,mk_trans,mk_refl,trans_refl] at h
    have hh := congrArg (fun q => q.trans (pathClass (H.evalAt start)).symm) h
    simp only [trans_assoc,trans_symm,trans_refl] at hh
    exact hh
  · rintro ⟨H⟩
    let r := fun z : I × I => (z.1,around z.2)
    have hr : Continuous r := continuous_fst.prodMk (around.continuous.comp continuous_snd)
    have hq : IsQuotientMap r := by
      apply hr.isClosedMap.isQuotientMap hr
      rintro ⟨t,x⟩
      obtain ⟨s,rfl⟩ := around_surjective x
      exact ⟨(t,s),rfl⟩
    let G := fun z : I × Sphere 1 => free (H.eval z.1) z.2
    have hc : Continuous G := by
      apply hq.continuous_iff.mpr
      have he : G ∘ r = ⇑H := funext fun z => free_around (H.eval z.1) z.2
      rw [he]
      exact H.continuous
    refine ⟨f start,⟨⟨⟨G,hc⟩,?_,?_⟩⟩⟩
    · intro z
      obtain ⟨s,rfl⟩ := around_surjective z
      change free (H.eval 0) (around s) = _
      rw [free_around,H.eval_zero]
      rfl
    · intro z
      obtain ⟨s,rfl⟩ := around_surjective z
      change free (H.eval 1) (around s) = _
      rw [free_around,H.eval_one]
      rfl

theorem free_null (p : Path x x) :
    (∃ y, (free p).Homotopic (.const _ y)) ↔ p.Homotopic (Path.refl x) := by
  rw [traverse_null]
  constructor
  · intro h
    have h' := h.pathCast (free_start p).symm (free_start p).symm
    rw [traverse_free] at h'
    exact h'.trans ((show (Path.refl ((free p) start)).cast (free_start p).symm
      (free_start p).symm = Path.refl x from Path.ext (funext fun _ => free_start p)) ▸
      Path.Homotopic.refl _)
  · intro h
    have h' := h.pathCast (free_start p) (free_start p)
    have he : p.cast (free_start p) (free_start p) = traverse (free p) :=
      Path.ext (funext fun t => (free_around p t).symm)
    have hr : (Path.refl x).cast (free_start p) (free_start p) = Path.refl (free p start) :=
      Path.ext (funext fun _ => (free_start p).symm)
    rwa [he,hr] at h'

end TwoLink.External.Spin
