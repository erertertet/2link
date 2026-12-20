module

public import TwoLink.External.ComplementDiscrete
public import TwoLink.External.ComplementSign

/-!
# Orienting the normal bundle on each component

Signs of changes of local frame give a discrete cocycle. The simple
connectivity of every component supplies a compatible choice of signs.
Conjugating some frames then makes every transition a rotation.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.PlaneFrame

open scoped Topology

variable {X : Type} [TopologicalSpace X] {P : X → Submodule ℝ (E 4)}

structure Atlas (P : X → Submodule ℝ (E 4)) where
  U : X → Set X
  ho : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  F : X → X → Basis
  smooth : ∀ i x, x ∈ U i → Varies (F i) x
  valid : ∀ i x, x ∈ U i → plane (F i x) = P x

structure Oriented (P : X → Submodule ℝ (E 4)) extends Atlas P where
  compat : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ z, F i x (angle (F i x) (F j x) * z) = F j x z

theorem complex_frame {x : X} (U : Set X) (ho : IsOpen U) (hx : x ∈ U)
    (F : U → (E 2 →ₗᵢ[ℝ] E 4))
    (hc : Continuous (fun p : U × E 2 => F p.1 p.2))
    (hr : ∀ y : U, LinearMap.range (F y).toLinearMap = P y) :
    ∃ G : X → Basis, (∀ y ∈ U, Varies G y) ∧ (∀ y ∈ U, plane (G y) = P y) := by
  classical
  let b : X → U := fun y => if h : y ∈ U then ⟨y,h⟩ else ⟨x,hx⟩
  have hb (y : X) (hy : y ∈ U) : (b y).val = y := by simp [b,hy]
  let e := Complex.orthonormalBasisOneI.repr
  let G (y : X) : Basis := (F (b y)).comp e.toLinearIsometry
  refine ⟨G,?_,?_⟩
  · intro y hy z
    have hs : ContinuousAt b y := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      apply (continuousAt_id (x := y)).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hy] with t ht
      exact hb t ht
    have h₁ : ContinuousAt (fun p : X × ℂ => b p.1) (y,z) :=
      hs.comp (x := (y,z)) (f := Prod.fst) continuous_fst.continuousAt
    exact hc.continuousAt.comp (h₁.prodMk (e.continuous.comp continuous_snd).continuousAt)
  · intro y hy
    rw [← show P (b y).val = P y from congrArg P (hb y hy),← hr]
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨e z,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := e.surjective z
      exact ⟨t,rfl⟩

namespace Atlas

variable (A : Atlas P)

theorem same {i j x : X} (hi : x ∈ A.U i) (hj : x ∈ A.U j) :
    plane (A.F i x) = plane (A.F j x) :=
  (A.valid i x hi).trans (A.valid j x hj).symm

def transition (i j x : X) : ℤˣ := sign (A.F i x) (A.F j x)

theorem transition_cont (i j : X) : ContinuousOn (A.transition i j) (A.U i ∩ A.U j) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply sign_cont (A.smooth i x hx.1) (A.smooth j x hx.2)
  filter_upwards [((A.ho i).inter (A.ho j)).mem_nhds hx] with y hy
  exact A.same hy.1 hy.2

theorem transition_mul (i j k x : X) (hi : x ∈ A.U i) (hj : x ∈ A.U j) (hk : x ∈ A.U k) :
    A.transition i j x * A.transition j k x = A.transition i k x :=
  sign_mul (A.same hi hj) (A.same hj hk)

def oriented (s : X → X → ℤˣ) (hc : ∀ i, ContinuousOn (s i) (A.U i))
    (he : ∀ i j x, x ∈ A.U i → x ∈ A.U j → A.transition i j x * s j x = s i x) :
    Oriented P where
  U := A.U
  ho := A.ho
  center := A.center
  F i x := reorient (A.F i x) (s i x)
  smooth i x h := (A.smooth i x h).reorient ((hc i).continuousAt ((A.ho i).mem_nhds h))
  valid i x h := (reorient_plane _ _).trans (A.valid i x h)
  compat i j x hi hj := reorient_compare (A.same hi hj) (he i j x hi hj)

end Atlas

variable {m : ℕ} {L : TwoLink m}

theorem orient (T : NormalTube L) : Nonempty (Oriented T.plane) := by
  choose U ho hx F hc hr using T.localFrame
  choose G hv hg using fun x => complex_frame (P := T.plane)
    (U x) (ho x) (hx x) (F x) (hc x) (hr x)
  let A : Atlas T.plane := ⟨U,ho,hx,G,hv,hg⟩
  obtain ⟨s,hs,he⟩ := VK.discrete_link A.U A.ho (fun x => ⟨x,A.center x⟩)
    A.transition A.transition_cont A.transition_mul
  exact ⟨A.oriented s hs he⟩

end TwoLink.External.PlaneFrame
