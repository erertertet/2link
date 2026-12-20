module

public import TwoLink.External.CrossOp

/-!
# Acyclic models for chain products

To extend a product through a new bidegree, form the prescribed boundary
on the universal pair of simplices. Their product is contractible, hence
every positive-degree cycle fills. Naturality transports the chosen
filling to every pair of chains.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Cross

open Convexity
open scoped unitInterval

variable {p q k : ℕ}

def collapse (v : I × Delta p) : Delta p :=
  point (fun i => (1 - v.1.val) * v.2.weights i + v.1.val * (center p).weights i)
    (fun i => add_nonneg
      (mul_nonneg (sub_nonneg.mpr v.1.property.2) (v.2.weights_nonneg i))
      (mul_nonneg v.1.property.1 ((center p).weights_nonneg i))) (by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        simp only [StdSimplex.total_of_fintype,mul_one,sub_add_cancel])

lemma simplex_contractible (p : ℕ) : ContractibleSpace (Delta p) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨center p,⟨{
    toFun := collapse
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (p+1))).continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous fun v : I × Delta p =>
      (1 - v.1.val) * v.2.weights j + v.1.val * (center p).weights j
    fun_prop
  · intro x
    apply StdSimplex.ext
    ext i
    change (1 - (0 : ℝ)) * x.weights i + 0 * (center p).weights i = x.weights i
    simp
  · intro x
    apply StdSimplex.ext
    ext i
    change (1 - (1 : ℝ)) * x.weights i + 1 * (center p).weights i = (center p).weights i
    simp

def universal (p : ℕ) := single (ContinuousMap.id (Delta p))

lemma universal_map {X : Type} [TopologicalSpace X] (ρ : Simplex p X) :
    single ρ = push p ρ (universal p) := by rw [universal,push_single]; rfl

open Op

variable (L : Op p (q+1) (k+1)) (R : Op (p+1) q (k+1)) (s : ℤ)

structure WithBoundary where
  op : Op (p+1) (q+1) (k+2)
  rule : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Chain (p+1) X) (b : Chain (q+1) Y),
    d (k+1) (op.mul a b) = L.mul (d p a) b + s • R.mul a (d q b)

def prescribed := L.mul (d p (universal (p+1))) (universal (q+1)) +
    s • R.mul (universal (p+1)) (d q (universal (q+1)))

theorem can_fill (hc : d k (prescribed L R s) = 0) :
    ∃ w, d (k+1) w = prescribed L R s := by
  have := simplex_contractible (p+1)
  have := simplex_contractible (q+1)
  have : Subsingleton (Ambient.H (k+1) (Delta (p+1) × Delta (q+1))) :=
    contractible_homology _ _
  exact (represents_class (⟨_,hc⟩ : Cycles k _)).zero_iff.mp (Subsingleton.elim _ _)

theorem single_rule (u : Op (p+1) (q+1) (k+2)) (he : d (k+1) u.code = prescribed L R s)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ : Simplex (p+1) X) (τ : Simplex (q+1) Y) :
    d (k+1) (u.mul (single ρ) (single τ)) =
      L.mul (d p (single ρ)) (single τ) + s • R.mul (single ρ) (d q (single τ)) := by
  rw [single_mul,d_push,he,universal_map ρ,universal_map τ,d_push,d_push,L.natural,R.natural,
    prescribed,map_add,map_zsmul]

def fill (hc : d k (prescribed L R s) = 0) : WithBoundary L R s where
  op := ⟨(can_fill L R s hc).choose⟩
  rule a b := by
    let u : Op (p+1) (q+1) (k+2) := ⟨(can_fill L R s hc).choose⟩
    have he := @single_rule p q k L R s u (can_fill L R s hc).choose_spec
    change d (k+1) (u.mul a b) = _
    rw [chain_sum a,chain_sum b]
    simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,he,
      smul_add,Finset.sum_add_distrib,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro ρ _
    rw [smul_comm s (b τ),smul_comm s (a ρ)]

end TwoLink.Singular.Cross
