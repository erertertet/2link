module

public import TwoLink.External.SingularSimplex

/-!
# Concrete integral singular chains

Chains are finitely supported functions on continuous simplices.
Maps and boundaries are given by their values on the generators.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

variable {X Y Z A : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [AddCommGroup A] {n : ℕ}

abbrev Chain (n : ℕ) (X : Type) [TopologicalSpace X] := Simplex n X →₀ ℤ

def single (σ : Simplex n X) : Chain n X := Finsupp.single σ 1

def lift (g : Simplex n X → A) : Chain n X →+ A :=
  (Finsupp.linearCombination ℤ g).toAddMonoidHom

@[simp] lemma lift_single (g : Simplex n X → A) (σ : Simplex n X) :
    lift g (single σ) = g σ := by
  change Finsupp.linearCombination ℤ g (Finsupp.single σ 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

lemma chain_ext {f g : Chain n X →+ A} (h : ∀ σ, f (single σ) = g (single σ)) : f = g := by
  apply Finsupp.addHom_ext
  intro σ k
  have e : Finsupp.single σ k = k • single σ := by
    change (Finsupp.singleAddHom σ) k = k • (Finsupp.singleAddHom σ) (1 : ℤ)
    rw [← map_zsmul,zsmul_eq_mul,mul_one,Int.cast_id]
  rw [e,map_zsmul,map_zsmul,h]

lemma chain_sum (c : Chain n X) : c = ∑ σ ∈ c.support, c σ • single σ := by
  have e : lift (single (X := X) (n := n)) = AddMonoidHom.id _ :=
    chain_ext fun σ => lift_single _ _
  calc
    c = lift single c := by rw [e]; rfl
    _ = _ := Finsupp.linearCombination_apply _ _

def push (n : ℕ) (f : C(X,Y)) : Chain n X →+ Chain n Y :=
  lift fun σ => single (f.comp σ)

@[simp] lemma push_single (f : C(X,Y)) (σ : Simplex n X) :
    push n f (single σ) = single (f.comp σ) := lift_single _ _

@[simp] lemma push_id (c : Chain n X) : push n (ContinuousMap.id X) c = c := by
  have he : push n (ContinuousMap.id X) = AddMonoidHom.id _ :=
    chain_ext fun σ => push_single _ _
  exact DFunLike.congr_fun he c

lemma push_comp (g : C(Y,Z)) (f : C(X,Y)) (c : Chain n X) :
    push n (g.comp f) c = push n g (push n f c) := by
  have he : push n (g.comp f) = (push n g).comp (push n f) := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,push_single,push_single,push_single]
    rfl
  exact DFunLike.congr_fun he c

def d (n : ℕ) : Chain (n+1) X →+ Chain n X :=
  lift fun σ => ∑ i : Fin (n+2), (-1 : ℤ)^i.val • single (face σ i)

lemma d_single (σ : Simplex (n+1) X) :
    d n (single σ) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • single (face σ i) :=
  lift_single _ _

lemma d_edge (σ : Simplex 1 X) :
    d 0 (single σ) = single (face σ 0) - single (face σ 1) := by
  simp [d_single,Fin.sum_univ_succ,sub_eq_add_neg]

lemma d_triangle (σ : Simplex 2 X) :
    d 1 (single σ) = single (face σ 0) - single (face σ 1) + single (face σ 2) := by
  simp [d_single,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

lemma d_tetrahedron (σ : Simplex 3 X) :
    d 2 (single σ) = single (face σ 0) - single (face σ 1) +
      single (face σ 2) - single (face σ 3) := by
  simp [d_single,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]

lemma d_push (f : C(X,Y)) (c : Chain (n+1) X) :
    d n (push (n+1) f c) = push n f (d n c) := by
  have he : (d n).comp (push (n+1) f) = (push n f).comp (d n) := by
    apply chain_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,push_single,d_single,map_sum,map_zsmul]
    rfl
  exact DFunLike.congr_fun he c

abbrev Cycles (n : ℕ) (X : Type) [TopologicalSpace X] : AddSubgroup (Chain (n+1) X) :=
  (d n).ker

lemma cycle_d (x : Cycles n X) : d n x.val = 0 := x.property

def pushCycles (n : ℕ) (f : C(X,Y)) : Cycles n X →+ Cycles n Y :=
  ((push (n+1) f).comp (Cycles n X).subtype).codRestrict (Cycles n Y) (by
    intro x
    change d n (push (n+1) f x.val) = 0
    rw [d_push,cycle_d,map_zero])

@[simp] lemma pushCycles_val (f : C(X,Y)) (x : Cycles n X) :
    (pushCycles n f x).val = push (n+1) f x.val := rfl

end TwoLink.Singular
