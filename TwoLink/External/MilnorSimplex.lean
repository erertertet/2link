module

public import TwoLink.External.MilnorCover
public import TwoLink.External.SingularHZero
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifts of singular simplices

The deck transformations act freely on singular simplices. Two lifts
of the same simplex differ by a unique element of the group.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Set Topology Convexity Singular

variable {P : Type} [Group P] {n : ℕ}

def weights (x : Delta n) : Fin (n+1) → ℝ := x.weights

theorem weights_embedding (n : ℕ) : IsEmbedding (weights (n := n)) :=
  StdSimplex.isEmbedding_toFun_comp_weights _ _

theorem weights_convex (n : ℕ) : Convex ℝ (range (weights (n := n))) := by
  unfold weights
  rw [StdSimplex.range_toFun_comp_weights]
  simp only [iInter_ofPred]
  intro x hx y hy a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  simp only [mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [show ∑ i, x i = 1 from hx.2,show ∑ i, y i = 1 from hy.2,mul_one,mul_one,h]

theorem delta_contractible (n : ℕ) : ContractibleSpace (Delta n) := by
  have := (weights_convex n).contractibleSpace ⟨_,mem_range_self (center n)⟩
  exact (weights_embedding n).toHomeomorph.contractibleSpace

theorem delta_local (n : ℕ) : LocallyPathConnectedSpace (Delta n) := by
  have := (weights_convex n).locallyPathConnectedSpace
  exact (weights_embedding n).toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace

def act (g : P) : C(Total P,Total P) := ⟨fun x => g • x,continuous_const_smul g⟩

theorem act_mul (g h : P) : act (g*h) = (act g).comp (act h) :=
  ContinuousMap.ext fun _ => mul_smul _ _ _

theorem act_one : act (1 : P) = ContinuousMap.id _ :=
  ContinuousMap.ext fun _ => one_smul _ _

theorem proj_act (g : P) : proj.comp (act g) = proj :=
  ContinuousMap.ext fun _ => proj_smul _ _

theorem simplex_lifts (σ : Simplex n (Base P)) :
    ∃ τ : Simplex n (Total P), proj.comp τ = σ := by
  have := delta_contractible n
  have := delta_local n
  obtain ⟨x,hx⟩ := onto P (σ (center n))
  obtain ⟨τ,⟨_,h⟩,_⟩ := (covering P).existsUnique_continuousMap_lifts σ (center n) x hx
  exact ⟨τ,ContinuousMap.ext fun t => congrFun h t⟩

def up (σ : Simplex n (Base P)) : Simplex n (Total P) := (simplex_lifts σ).choose

@[simp] theorem proj_up (σ : Simplex n (Base P)) : proj.comp (up σ) = σ :=
  (simplex_lifts σ).choose_spec

theorem related {σ τ : Simplex n (Total P)} (h : proj.comp σ = proj.comp τ) :
    ∃ g : P, (act g).comp σ = τ := by
  have := delta_contractible n
  obtain ⟨g,hg⟩ := (quotient_cover P).apply_eq_iff_mem_orbit.mp
    (show proj (τ (center n)) = proj (σ (center n)) from DFunLike.congr_fun h.symm _)
  refine ⟨g,ContinuousMap.coe_injective ((covering P).eq_of_comp_eq
    ((act g).comp σ).continuous τ.continuous ?_ (center n) hg)⟩
  exact funext fun x => (proj_smul _ _).trans (DFunLike.congr_fun h x)

theorem unique {σ : Simplex n (Total P)} {g h : P}
    (e : (act g).comp σ = (act h).comp σ) : g = h :=
  (quotient_cover P).isCancelSMul.right_cancel _ _ (σ (center n)) (DFunLike.congr_fun e _)

def translate (σ : Simplex n (Total P)) : P := (related (proj_up (proj.comp σ))).choose

theorem translate_spec (σ : Simplex n (Total P)) :
    (act (translate σ)).comp (up (proj.comp σ)) = σ :=
  (related (proj_up (proj.comp σ))).choose_spec

theorem translate_act (g : P) (σ : Simplex n (Total P)) :
    translate ((act g).comp σ) = g * translate σ := by
  apply unique (σ := up (proj.comp σ))
  have e := translate_spec ((act g).comp σ)
  rw [← ContinuousMap.comp_assoc proj,proj_act] at e
  rw [act_mul,ContinuousMap.comp_assoc,translate_spec,e]

end TwoLink.External.Milnor
