module

public import TwoLink.Ambient.Links

/-!
# Actual disjoint smooth balls in X × I

Each disk is smoothly extended near the closed Euclidean ball. Its radial
collar makes the prescribed embedding, including its parametrization,
the intersection with the bottom boundary. The top level is disjoint.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open Manifold
open scoped ContDiff Manifold unitInterval

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] {m : ℕ}

namespace Link

structure Balls (L : Link X m) where
  disk : Fin m → E 3 → X × ℝ
  smooth : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1,
    ContMDiffAt (𝓡 3) ((𝓡 4).prod (𝓘(ℝ, ℝ))) ∞ (disk i) x
  immersion : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1,
    Function.Injective (mfderiv (𝓡 3) ((𝓡 4).prod (𝓘(ℝ, ℝ))) (disk i) x)
  inj : ∀ i, Set.InjOn (disk i) (Metric.closedBall 0 1)
  disjoint : Pairwise fun i j => Disjoint (disk i '' Metric.closedBall 0 1)
    (disk j '' Metric.closedBall 0 1)
  height : ∀ i, ∀ x ∈ Metric.closedBall (0 : E 3) 1, (disk i x).2 ∈ Set.Ico (0 : ℝ) 1
  interior : ∀ i, ∀ x ∈ Metric.ball (0 : E 3) 1, 0 < (disk i x).2
  collar : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i (x : Sphere 2) (r : ℝ), r ∈ Set.Icc a 1 →
    disk i (r • (x : E 3)) = (L.sphere i x, 1-r)

def Slice (L : Link X m) := Nonempty L.Balls

namespace Balls

variable {L : Link X m} (B : L.Balls)

theorem boundary (i : Fin m) (x : Sphere 2) : B.disk i x = (L.sphere i x,0) := by
  obtain ⟨a,_,ha,h⟩ := B.collar
  simpa only [one_smul,sub_self] using h i x 1 ⟨ha.le,le_rfl⟩

abbrev Exterior := {p : X × I // ∀ i, ∀ u ∈ Metric.closedBall (0 : E 3) 1,
  B.disk i u ≠ (p.1,(p.2 : ℝ))}

abbrev GroupAt (x : B.Exterior) := FundamentalGroup B.Exterior x

/-- The inclusion of the specified bottom link exterior. -/
def bottom : C(L.Exterior,B.Exterior) where
  toFun x := ⟨(x.val,0), by
    intro i u hu he
    have hx : u ∈ Metric.sphere (0 : E 3) 1 := by
      apply Metric.mem_sphere.mpr
      apply (Metric.mem_closedBall.mp hu).eq_of_not_lt
      intro h
      have hp := B.interior i u (Metric.mem_ball.mpr h)
      rw [he] at hp
      exact lt_irrefl 0 hp
    have h := (B.boundary i ⟨u,hx⟩).symm.trans he
    exact x.property (Set.mem_iUnion.mpr ⟨i,⟨⟨u,hx⟩,congrArg Prod.fst h⟩⟩)⟩
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtypeVal.prodMk continuous_const

/-- The top copy actually lies in the ball exterior. -/
def top : C(X,B.Exterior) where
  toFun x := ⟨(x,1), by
    intro i u hu he
    have h := (B.height i u hu).2
    rw [he] at h
    exact lt_irrefl 1 h⟩
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_id.prodMk continuous_const

def project : C(B.Exterior,X) := ⟨fun x => x.val.1,continuous_subtypeVal.fst⟩

theorem split (n : ℕ) (x : H n X) : push n B.project (push n B.top x) = x :=
  push_split n B.top B.project (fun _ => rfl) x

def inclusion (x : L.Exterior) : L.GroupAt x →* B.GroupAt (B.bottom x) :=
  FundamentalGroup.map B.bottom x

/-- Contract each sphere through its ball and project to X. -/
def contraction (i : Fin m) : ContinuousMap.Homotopy
    (ContinuousMap.const (Sphere 2) (B.disk i 0).1) (L.component i) where
  toFun p := (B.disk i ((p.1 : ℝ) • (p.2 : E 3))).1
  continuous_toFun := by
    let s : I × Sphere 2 → E 3 := fun p => (p.1 : ℝ) • (p.2 : E 3)
    have hs : Continuous s := continuous_fst.subtypeVal.smul continuous_snd.subtypeVal
    have hmem (p : I × Sphere 2) : s p ∈ Metric.closedBall (0 : E 3) 1 := by
      have he : ‖(p.2 : E 3)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
      rw [Metric.mem_closedBall,dist_zero_right]
      simpa only [s,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
        using p.1.property.2
    exact (continuous_iff_continuousAt.mpr fun p =>
      (B.smooth i _ (hmem p)).continuousAt.comp (hs.continuousAt (x := p))).fst
  map_zero_left x := by simp
  map_one_left x := by
    simp only [show ((1 : I) : ℝ) = 1 from rfl,one_smul]
    exact congrArg Prod.fst (B.boundary i x)

end Balls

theorem Slice.null {L : Link X m} (h : L.Slice) : L.Null := by
  obtain ⟨B⟩ := h
  intro i z
  have hp : Subsingleton (H₂ Unit) := ModuleCat.isZero_iff_subsingleton.mp
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) 2 (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by decide))
  let p := ContinuousMap.const (Sphere 2) ()
  let q := ContinuousMap.const Unit (B.disk i 0).1
  have he : q.comp p = ContinuousMap.const (Sphere 2) (B.disk i 0).1 := rfl
  rw [classOf, ← push_homotopy 2 (B.contraction i), ← he, push_comp,
    show push 2 p z = 0 from hp.elim _ _,map_zero]

end Link
end TwoLink.Ambient
