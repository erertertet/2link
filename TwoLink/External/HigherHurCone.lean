module

public import TwoLink.External.HigherHurMotion
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TwoLink.External.HurEdges

/-!
# From a cap simplex to a relative null homotopy

Sweep the initial face linearly toward the opposite vertex. The boundary
of the face remains in the union of the other faces during the sweep.
In dimension one simple connectivity supplies the required cap directly.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Singular Convexity Hur Prism
local notation "I" => unitInterval

variable {X : Type} [TopologicalSpace X] {n : ℕ} {y : X}

namespace Cone

def coord (p : P n) (i : Fin (n+2)) : ℝ :=
  p.1.val * (StdSimplex.single (0 : Fin (n+2))).weights i +
    (1-p.1.val) * (incl 0 p.2).weights i

lemma nonneg (p : P n) (i) : 0 ≤ coord p i := by
  refine add_nonneg (mul_nonneg p.1.property.1 ?_) (mul_nonneg (sub_nonneg.mpr p.1.property.2) ?_)
  · exact StdSimplex.weights_nonneg _
  · exact StdSimplex.weights_nonneg _

lemma total (p : P n) : ∑ i, coord p i = 1 := by
  simp only [coord,Finset.sum_add_distrib,← Finset.mul_sum]
  simp

def point (p : P n) : Delta (n+1) where
  weights := Finsupp.equivFunOnFinite.symm (coord p)
  nonneg i := by simpa using nonneg p i
  total := by simpa [Finsupp.sum_fintype] using total p

lemma continuous_point : Continuous (point (n := n)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous fun p : P n => coord p i
  exact (continuous_fst.subtypeVal.mul continuous_const).add
    ((continuous_const.sub continuous_fst.subtypeVal).mul
      ((StdSimplex.continuous_weights_apply ℝ i).comp ((incl 0).continuous.comp continuous_snd)))

lemma point_zero (x : Delta n) : point (0,x) = incl 0 x := by
  ext i
  simp [point,coord]

lemma point_one (x : Delta n) : point (1,x) = StdSimplex.single 0 := by
  ext i
  simp [point,coord]

lemma point_side (t : I) (i : Fin (n+2)) (x : Delta n) :
    (point (t,incl i x)).weights i.succ = 0 := by
  change coord (t,incl i x) i.succ = 0
  have h : (incl 0 (incl i x)).weights i.succ = 0 :=
    (incl_weight 0 i _).trans (incl_zero i x)
  simp [coord,h]

end Cone

namespace Based

def Relative (a : Based n y) : Prop :=
  ∃ H : ContinuousMap.Homotopy a.simplex (.const _ y),
    ∀ t (i : Fin (n+2)) x, H (t,incl i x) = y

theorem Caps.relative {a : Based n y} (h : a.Caps) : a.Relative := by
  obtain ⟨τ,h₀,hτ⟩ := h
  have hb (p : Delta (n+2)) (i : Fin (n+2)) (hp : p.weights i.succ = 0) : τ p = y := by
    obtain ⟨z,rfl⟩ := (incl_zero_iff _ _).mp hp
    exact DFunLike.congr_fun (hτ i) z
  let g : C(P (n+1),X) := ⟨τ ∘ Cone.point,τ.continuous.comp Cone.continuous_point⟩
  refine ⟨⟨g,?_,?_⟩,fun t i x => hb _ i (Cone.point_side t i x)⟩
  · intro x
    change τ (Cone.point (0,x)) = _
    rw [Cone.point_zero]
    exact DFunLike.congr_fun h₀ x
  · intro x
    change τ (Cone.point (1,x)) = y
    rw [Cone.point_one]
    apply hb _ 0
    simp

theorem edge_caps [SimplyConnectedSpace X] (a : Based 0 y) : a.Caps := by
  have h₀ : a.simplex (.single 0) = y := by
    have h := DFunLike.congr_fun (a.on_face 1) (.single 0)
    rw [face_apply,incl_single] at h
    exact h
  have h₁ : a.simplex (.single 1) = y := by
    have h := DFunLike.congr_fun (a.on_face 0) (.single 0)
    rw [face_apply,incl_single] at h
    exact h
  let q := (along a.simplex).cast h₀.symm h₁.symm
  have hq : edge q = a.simplex := edge_along _
  obtain ⟨τ,ht,hs,hu⟩ := realize (p := Path.refl y) (q := q) (r := Path.refl y)
    (Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _))
  refine ⟨τ,hs.trans hq,fun i => ?_⟩
  fin_cases i
  · exact hu
  · exact ht

end Based
end TwoLink.External.HigherHur
