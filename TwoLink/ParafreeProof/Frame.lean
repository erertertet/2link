module

public import TwoLink.ParafreeProof.Recurrence
public import TwoLink.ParafreeProof.Cut

/-!
# Cyclic coordinates and two-sided propagation in the kernel
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

open Gradient

/-- Right translations preserving a function form a subgroup, also for
functions with no equivariance assumed. -/
def periods {G K : Type} [Group G] (f : G → K) : Subgroup G where
  carrier := {a | ∀ g, f (g*a) = f g}
  one_mem' := by intro g; rw [mul_one]
  mul_mem' := by intro a b ha hb g; rw [← mul_assoc,hb,ha]
  inv_mem' := by intro a ha g; simpa using (ha (g*a⁻¹)).symm

structure Frame (W X Y : Type) [Group W] where
  χ : W →* Multiplicative ℤ
  t : W
  ht₁ : χ t = .ofAdd 1
  x : X → χ.ker
  y : Y → χ.ker
  gen : ∀ H : Subgroup W, t ∈ H → (∀ j, (x j : W) ∈ H) → (∀ i, (y i : W) ∈ H) → H = ⊤

namespace Frame

variable {W X Y : Type} [Group W] (D : Frame W X Y) {p d : ℕ}

def first : Option X → W
  | none => D.t
  | some j => D.x j

def extra (i : Y) : W := D.y i

structure Controlled (p d : ℕ) : Prop where
  comparison : PComparison p (FreeGroup.lift D.first)
  residual : ResiduallyP p W
  back : Back p D.χ D.first D.extra d
  front : Back p D.χ⁻¹ D.first D.extra d

def slide (n : ℤ) (a : D.χ.ker) : D.χ.ker := MulAut.conjNormal (D.t^n) a

lemma slide_up (n : ℤ) (a : D.χ.ker) :
    MulAut.conjNormal D.t (D.slide n a) = D.slide (n+1) a := by
  unfold slide
  rw [← MulAut.mul_apply,← map_mul,add_comm,zpow_one_add]

def base (g : W) : D.χ.ker := ⟨g * D.t^(-ht D.χ g),by
  rw [MonoidHom.mem_ker,map_mul,Cyclic.height_pow D.ht₁]
  exact Multiplicative.toAdd.injective (by simp [ht])⟩

@[simp] lemma base_coe (g : D.χ.ker) : D.base g = g := by
  apply Subtype.ext
  simp [base,ht,MonoidHom.mem_ker.mp g.property]

@[simp] lemma base_pow (n : ℤ) : D.base (D.t^n) = 1 := by
  apply Subtype.ext
  simp [base,ht_zpow D.ht₁]

@[simp] lemma base_t (g : W) : D.base (g*D.t) = D.base g := by
  apply Subtype.ext
  change g*D.t * D.t^(-ht D.χ (g*D.t)) = g * D.t^(-ht D.χ g)
  rw [ht_mul,show ht D.χ D.t = 1 from congrArg Multiplicative.toAdd D.ht₁,
    mul_assoc,← zpow_one_add,show 1 + -(ht D.χ g + 1) = -ht D.χ g by omega]

lemma base_mul (g : W) (a : D.χ.ker) :
    D.base (g*a) = D.base g * D.slide (ht D.χ g) a := by
  apply Subtype.ext
  have ha : ht D.χ a = 0 := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp a.property)
  simp only [base,ht_mul,ha,add_zero,Subgroup.coe_mul,slide,MulAut.conjNormal_apply,zpow_neg]
  group

lemma delta_slide {A : Type} [AddCommGroup A] (f : W → A) (hf : D.t ∈ periods f)
    (g : W) (n : ℤ) (a : D.χ.ker) :
    delta f g (D.slide n a) = delta f (g*D.t^n) a := by
  have he (k : ℤ) (w : W) : f (w * D.t^k) = f w := (periods f).zpow_mem hf k w
  rw [delta,delta,slide,MulAut.conjNormal_apply,← mul_assoc,← mul_assoc,← zpow_neg,he,he]

/-- Any subgroup containing all the shifts contains the kernel. -/
theorem generates (H : Subgroup D.χ.ker)
    (hx : ∀ n j, D.slide n (D.x j) ∈ H) (hy : ∀ n i, D.slide n (D.y i) ∈ H) :
    H = ⊤ := by
  classical
  let f (w : W) := D.base w ∈ H
  have fix (a : D.χ.ker) (ha : ∀ n, D.slide n a ∈ H) : (a : W) ∈ periods f := by
    intro g
    apply propext
    simp only [f,base_mul]
    exact H.mul_mem_cancel_right (ha _)
  have all := D.gen (periods f) (fun g => by simp [f])
    (fun j => fix _ (fun n => hx n j)) (fun i => fix _ (fun n => hy n i))
  apply top_unique
  intro g _
  have hg : f (1*g) = f 1 := (show (g : W) ∈ periods f by rw [all]; trivial) 1
  have hb : D.base 1 = 1 := by simpa using D.base_pow 0
  simp only [one_mul,f,base_coe,hb] at hg
  exact hg.mpr H.one_mem

variable {D}

theorem Controlled.step [Fact p.Prime] (h : D.Controlled p d)
    (H : Subgroup D.χ.ker) (hx : ∀ n j, D.slide n (D.x j) ∈ H)
    (n : ℤ) (hfar : (d:ℤ) < n ∨ n < -(d:ℤ))
    (hy : ∀ m : ℤ, m.natAbs < n.natAbs → ∀ i, D.slide m (D.y i) ∈ H) :
    ∀ i, D.slide n (D.y i) ∈ H := by
  classical
  let f (w : W) : ZMod p := if D.base (D.t^n*w) ∈ H then 1 else 0
  have per (w : W) (a : D.χ.ker) (ha : D.slide (n + ht D.χ w) a ∈ H) :
      delta f w a = 0 := by
    rw [delta_eq_zero]
    simp only [f,← mul_assoc,D.base_mul,ht_mul,ht_zpow D.ht₁,
      H.mul_mem_cancel_right ha]
  have xx (w : W) (j : Option X) : delta f w (D.first j) = 0 := by
    cases j with
    | none => rw [delta_eq_zero]; simp only [first,f,← mul_assoc,D.base_t]
    | some j => exact per _ _ (hx _ j)
  have yy : ∀ i, delta f 1 (D.extra i) = 0 := by
    rcases hfar with hp|hn
    · apply h.back f (fun w _ _ => xx w)
      intro w hw hw' i
      exact per _ _ (hy _ (by omega) i)
    · apply h.front f (fun w _ _ => xx w)
      intro w hw hw' i
      rw [ht_flip] at hw hw'
      exact per _ _ (hy _ (by omega) i)
  intro i
  have he := delta_eq_zero.mp (yy i)
  simp only [f,extra,one_mul,mul_one,D.base_mul,D.base_pow,ht_zpow D.ht₁,
    H.one_mem,ite_true] at he
  by_contra hn
  simp [hn] at he

theorem Controlled.generates [Fact p.Prime] (h : D.Controlled p d)
    (H : Subgroup D.χ.ker) (hx : ∀ n j, D.slide n (D.x j) ∈ H)
    (hy : ∀ n : ℤ, -(d:ℤ) ≤ n → n ≤ d → ∀ i, D.slide n (D.y i) ∈ H) : H = ⊤ := by
  apply D.generates H hx
  intro n
  generalize he : n.natAbs = k
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hn : (d:ℤ) < n ∨ n < -(d:ℤ)
    · exact h.step H hx n hn fun m hm => ih m.natAbs (by omega) m rfl
    · exact hy _ (by omega) (by omega)

end Frame
end TwoLink.Algebra
