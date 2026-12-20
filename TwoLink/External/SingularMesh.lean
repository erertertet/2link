module

public import TwoLink.External.SingularSubdivision

/-!
# Mesh estimate for barycentric subdivision

For a straight n-simplex in a standard simplex, one subdivision
contracts the coordinate diameter by at least the factor n/(n+1).
The estimate comes from omitting one zero summand when comparing
a vertex with the barycentre.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Convexity

variable {m n N : ℕ} {r : ℝ}

def ratio (n : ℕ) : ℝ := n / ((n : ℝ) + 1)

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

lemma ratio_lt_one (n : ℕ) : ratio n < 1 := by
  unfold ratio
  exact (div_lt_one (by positivity)).mpr (lt_add_one _)

lemma ratio_mono (h : n ≤ N) : ratio n ≤ ratio N := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [(Nat.cast_le (α := ℝ)).mpr h]

def Mesh (r : ℝ) (f : Simplex n (Delta m)) : Prop :=
  ∀ x y j, (f x).weights j - (f y).weights j ≤ r

variable {f : Simplex n (Delta m)}

lemma Straight.upper (hf : Straight f) {j : Fin (m+1)} {b : ℝ}
    (h : ∀ i, (vertices f i).weights j ≤ b) (x : Delta n) : (f x).weights j ≤ b := by
  rw [hf]
  calc
    _ ≤ ∑ i, x.weights i * b := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (x.weights_nonneg _)
    _ = b := by rw [← Finset.sum_mul,x.total_of_fintype,one_mul]

lemma Straight.lower (hf : Straight f) {j : Fin (m+1)} {b : ℝ}
    (h : ∀ i, b ≤ (vertices f i).weights j) (x : Delta n) : b ≤ (f x).weights j := by
  rw [hf]
  calc
    b = ∑ i, x.weights i * b := by rw [← Finset.sum_mul,x.total_of_fintype,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.weights_nonneg _)

lemma Straight.mesh (hf : Straight f)
    (h : ∀ i k j, (vertices f i).weights j - (vertices f k).weights j ≤ r) :
    Mesh r f := by
  intro x y j
  refine sub_le_iff_le_add.mpr ?_
  apply hf.upper
  intro i
  rw [← sub_le_iff_le_add,sub_le_comm]
  exact hf.lower (fun k => sub_le_comm.mp (h i k j)) y

lemma mean_gap (g : Fin (n+1) → ℝ) (h : ∀ i k, g i - g k ≤ r) (k : Fin (n+1)) :
    (∑ i, g i) / ((n : ℝ) + 1) - g k ≤ ratio n * r := by
  have e := Finset.sum_le_card_nsmul (Finset.univ.erase k) (fun i => g i - g k) r
    (fun i _ => h i k)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k),Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,
    Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    sub_self,sub_zero] at e
  rw [ratio,div_sub' (by positivity),div_mul_eq_mul_div,div_le_div_iff_of_pos_right
    (by positivity)]
  exact e

lemma Straight.center_weight_eq (hf : Straight f) (j : Fin (m+1)) :
    (f (center n)).weights j =
      (∑ i, (vertices f i).weights j) / ((n : ℝ) + 1) := by
  rw [hf,div_eq_inv_mul,Finset.mul_sum]
  rfl

lemma Straight.center_gap (hf : Straight f) (h : Mesh r f) (y : Delta n) (j : Fin (m+1)) :
    (f (center n)).weights j - (f y).weights j ≤ ratio n * r := by
  rw [sub_le_comm]
  apply hf.lower
  intro i
  rw [← sub_le_comm,hf.center_weight_eq]
  exact mean_gap (fun v => (vertices f v).weights j)
    (fun u v => h (StdSimplex.single u) (StdSimplex.single v) j) i

lemma Straight.gap_center (hf : Straight f) (h : Mesh r f) (y : Delta n) (j : Fin (m+1)) :
    (f y).weights j - (f (center n)).weights j ≤ ratio n * r := by
  rw [sub_le_iff_le_add]
  apply hf.upper
  intro i
  rw [← sub_le_iff_le_add,hf.center_weight_eq]
  have he := mean_gap (fun v => -(vertices f v).weights j) (r:=r) (fun u v => by
    rw [neg_sub_neg]
    exact h (StdSimplex.single v) (StdSimplex.single u) j) i
  rw [Finset.sum_neg_distrib,neg_div,neg_sub_neg] at he
  exact he

lemma Mesh.join {σ : Simplex n (Delta (n+1))} {f : Simplex (n+1) (Delta m)}
    (hf : Straight f) (h : Mesh r f) (hr : 0 ≤ r) (le : n+1 ≤ N)
    (hs : Mesh (ratio N * r) (f.comp σ)) :
    Mesh (ratio N * r) (f.comp (join (center (n+1)) σ)) := by
  have hle := mul_le_mul_of_nonneg_right (ratio_mono le) hr
  apply (hf.comp (straight_join _ _)).mesh
  intro i k j
  cases i using Fin.cases <;> cases k using Fin.cases <;>
    simp only [vertices,ContinuousMap.comp_apply,join_zero,join_succ]
  · rw [sub_self]; exact mul_nonneg (ratio_nonneg _) hr
  · exact (hf.center_gap h _ _).trans hle
  · exact (hf.gap_center h _ _).trans hle
  exact hs _ _ _

lemma Mesh.subdiv (hf : Straight f) (h : Mesh r f) (hr : 0 ≤ r) (le : n ≤ N) :
    On (fun σ => Mesh (ratio N * r) (f.comp σ)) (subdiv n) := by
  induction n with
  | zero =>
    intro σ _ x y j
    rw [Subsingleton.elim x y,sub_self]
    exact mul_nonneg (ratio_nonneg _) hr
  | succ n ih =>
    have he : On (fun σ => Mesh (ratio N * r) (f.comp σ))
        (act (subdiv n) (d n (standard (n+1)))) := by
      rw [standard,d_single,map_sum]
      apply On.sum
      intro i _
      rw [map_zsmul,act_single]
      apply On.smul
      change On _ (push _ (incl i) _)
      exact On.push_of _ (ih (hf.comp (straight_incl i)) (fun x y j => h _ _ _) (by omega))
    rw [subdiv]
    apply On.map
    intro σ hs
    rw [cone_single]
    exact On.single_of (Mesh.join hf h hr le (he σ hs))

lemma Mesh.sd {c : Chain n (Delta m)}
    (h : On (fun σ => Straight σ ∧ Mesh r σ) c) (hr : 0 ≤ r) :
    On (fun σ => Straight σ ∧ Mesh (ratio n * r) σ) (sd n c) := by
  apply On.map
  intro σ hσ
  rw [sd_single]
  have hs := h _ hσ
  apply On.push_of
  exact fun τ ht => ⟨hs.1.comp (straight_subdiv _ τ ht),
    Mesh.subdiv hs.1 hs.2 hr le_rfl _ ht⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def iter (n : ℕ) : ℕ → Chain n X →+ Chain n X
  | 0 => AddMonoidHom.id _
  | t+1 => (sd n).comp (iter n t)

@[simp] lemma iter_zero (c : Chain n X) : iter n 0 c = c := rfl

lemma iter_succ (t : ℕ) (c : Chain n X) : iter n (t+1) c = sd n (iter n t c) := rfl

lemma iter_push (f : C(X,Y)) (t : ℕ) (c : Chain n X) :
    iter n t (push n f c) = push n f (iter n t c) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ,iter_succ,ih,sd_push]

lemma iter_single (σ : Simplex n X) (t : ℕ) :
    iter n t (single σ) = push n σ (iter n t (standard n)) := by
  rw [← iter_push,push_standard]

lemma d_iter (t : ℕ) (c : Chain (n+1) X) :
    d n (iter (n+1) t c) = iter n t (d n c) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ,iter_succ,d_sd,ih]

theorem iter_mesh (n t : ℕ) :
    On (fun σ => Straight σ ∧ Mesh ((ratio n)^t) σ) (iter n t (standard n)) := by
  induction t with
  | zero =>
    rw [iter_zero,pow_zero,standard]
    refine On.single_of ⟨straight_id _,fun x y j => ?_⟩
    exact sub_le_self _ (y.weights_nonneg j) |>.trans (x.weights_apply_le_one _)
  | succ t ih =>
    rw [iter_succ,pow_succ']
    exact Mesh.sd ih (pow_nonneg (ratio_nonneg _) _)

end TwoLink.Singular
