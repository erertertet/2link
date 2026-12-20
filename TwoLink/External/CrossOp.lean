module

public import TwoLink.External.SingularCutProduct
public import TwoLink.External.DiagPair

/-!
# Natural operations on pairs of singular chains

An operation of bidegree (p,q) is specified by its value on the
universal pair of singular simplices. Evaluating it on any other
pair is bilinear, natural, and respects product support.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Cross

open Set Convexity

variable {p q k : ℕ} {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

structure Op (p q k : ℕ) where
  code : Chain k (Delta p × Delta q)

namespace Op

variable (u : Op p q k)

def mul : Chain p X →+ Chain q Y →+ Chain k (X × Y) :=
  lift fun σ => lift fun τ => push k (σ.prodMap τ) u.code

lemma single_mul (σ : Simplex p X) (τ : Simplex q Y) :
    u.mul (single σ) (single τ) = push k (σ.prodMap τ) u.code := by
  rw [mul,lift_single,lift_single]

lemma add_left (a a' : Chain p X) (b : Chain q Y) :
    u.mul (a+a') b = u.mul a b + u.mul a' b := by rw [map_add,AddMonoidHom.add_apply]

lemma sub_left (a a' : Chain p X) (b : Chain q Y) :
    u.mul (a-a') b = u.mul a b - u.mul a' b := by rw [map_sub,AddMonoidHom.sub_apply]

@[simp] lemma zero_left (b : Chain q Y) : u.mul (0 : Chain p X) b = 0 := by
  rw [map_zero,AddMonoidHom.zero_apply]

lemma smul_left (r : ℤ) (a : Chain p X) (b : Chain q Y) :
    u.mul (r • a) b = r • u.mul a b := by rw [map_zsmul,AddMonoidHom.smul_apply]

lemma eval_sum {ι M N : Type} [AddZeroClass M] [AddCommMonoid N]
    (s : Finset ι) (f : ι → M →+ N) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (AddMonoidHom.eval x) f s

lemma sum_left {ι : Type} (s : Finset ι) (a : ι → Chain p X) (b : Chain q Y) :
    u.mul (∑ i ∈ s, a i) b = ∑ i ∈ s, u.mul (a i) b := by rw [map_sum,eval_sum]

lemma natural (f : C(X,X')) (g : C(Y,Y')) (a : Chain p X) (b : Chain q Y) :
    u.mul (push p f a) (push q g b) = push k (f.prodMap g) (u.mul a b) := by
  rw [chain_sum a,chain_sum b]
  simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,push_single,single_mul,← push_comp]
  rfl

lemma inside {a : Chain p X} {b : Chain q Y} {U : Set X} {V : Set Y}
    (ha : Inside U a) (hb : Inside V b) : Inside (U ×ˢ V) (u.mul a b) := by
  obtain ⟨a,rfl⟩ := ha.lift
  obtain ⟨b,rfl⟩ := hb.lift
  rw [natural]
  apply On.push_of
  rintro σ _ _ ⟨x,rfl⟩
  exact ⟨(σ x).1.property,(σ x).2.property⟩

def transpose (u : Op p q k) : Op q p k := ⟨push k .prodSwap u.code⟩

lemma transpose_mul (b : Chain q Y) (a : Chain p X) :
    u.transpose.mul b a = push k .prodSwap (u.mul a b) := by
  rw [chain_sum a,chain_sum b]
  simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,single_mul,← push_comp]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [smul_comm (b σ)]
  change _ • _ • push k _ (push k .prodSwap u.code) = _
  rw [← push_comp]
  rfl

def add (u v : Op p q k) : Op p q k := ⟨u.code + v.code⟩

lemma add_mul (v : Op p q k) (a : Chain p X) (b : Chain q Y) :
    (u.add v).mul a b = u.mul a b + v.mul a b := by
  rw [chain_sum a,chain_sum b]
  simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,single_mul,add,map_add,
    smul_add,Finset.sum_add_distrib]

def neg (u : Op p q k) : Op p q k := ⟨-u.code⟩

lemma neg_mul (a : Chain p X) (b : Chain q Y) : u.neg.mul a b = -u.mul a b := by
  rw [chain_sum a,chain_sum b]
  simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,single_mul,neg,map_neg,
    smul_neg,Finset.sum_neg_distrib]

def row (p : ℕ) : Op p 0 p :=
  ⟨single (Product.horizontal (center 0))⟩

def col (q : ℕ) : Op 0 q q :=
  ⟨single (Product.vertical (center 0))⟩

lemma row_mul (a : Chain p X) (τ : Simplex 0 Y) :
    (row p).mul a (single τ) = push p (Product.horizontal (τ (center 0))) a := by
  rw [chain_sum a]
  simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,single_mul,row,push_single]
  rfl

lemma col_mul (σ : Simplex 0 X) (b : Chain q Y) :
    (col q).mul (single σ) b = push q (Product.vertical (σ (center 0))) b := by
  rw [chain_sum b]
  simp only [map_sum,map_zsmul,single_mul,col,push_single]
  rfl

lemma base : row 0 = col 0 := by
  have he : (Product.horizontal (X := Delta 0) (center 0)) =
      Product.vertical (Y := Delta 0) (center 0) :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rw [row,col,he]

lemma d_row (a : Chain (p+1) X) (b : Chain 0 Y) :
    d p ((row (p+1)).mul a b) = (row p).mul (d p a) b := by
  rw [chain_sum b]
  simp only [map_sum,map_zsmul,row_mul,d_push]

lemma d_col (a : Chain 0 X) (b : Chain (q+1) Y) :
    d q ((col (q+1)).mul a b) = (col q).mul a (d q b) := by
  rw [chain_sum a]
  simp only [map_sum,eval_sum,map_zsmul,AddMonoidHom.smul_apply,col_mul,d_push]

end Op
end TwoLink.Singular.Cross
