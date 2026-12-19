module

public import TwoLink.ParafreeProof.Potentials
public import TwoLink.CyclicSplit
public import Mathlib.Data.Int.Interval

/-!
# A finite alphabet argument for the Fox support estimate

A left truncation provides a rule that determines the y-increments at
height h from y-increments strictly below h and nearby x-increments.
On a finite quotient times the height axis, two distant bands below
the origin have the same y-data. Subtract a translate, then apply
the rule until just before the x-spike. This proves the consequence of
(3.2) needed in Lemma 4.1 without an Ore localization.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Gradient
open Filter

variable {W X Y Q : Type} [Group W] [Group Q]
  {χ : W →* Multiplicative ℤ} {x : X → W} {y : Y → W} {p d : ℕ}

def ht (χ : W →* Multiplicative ℤ) (w : W) : ℤ := (χ w).toAdd

@[simp] theorem ht_one (χ : W →* Multiplicative ℤ) : ht χ 1 = 0 := by simp [ht]
@[simp] theorem ht_mul (χ : W →* Multiplicative ℤ) (a b : W) :
    ht χ (a*b) = ht χ a + ht χ b := by simp [ht]
@[simp] theorem ht_inv (χ : W →* Multiplicative ℤ) (w : W) : ht χ w⁻¹ = - ht χ w := by simp [ht]
@[simp] theorem ht_flip (χ : W →* Multiplicative ℤ) (w : W) : ht χ⁻¹ w = - ht χ w := by
  simp [ht]

theorem ht_zpow {t : W} (h : χ t = .ofAdd 1) (k : ℤ) : ht χ (t^k) = k :=
  congrArg Multiplicative.toAdd (Cyclic.height_pow h k)

theorem ht_inj {v w : W} (h : ht χ v = ht χ w) : χ v = χ w :=
  Multiplicative.toAdd.injective h

/-- A one-sided, finite determination rule. -/
def Back (p : ℕ) (χ : W →* Multiplicative ℤ) (x : X → W) (y : Y → W) (d : ℕ) : Prop :=
  ∀ f : W → ZMod p,
    (∀ w, -(d:ℤ) ≤ ht χ w → ht χ w ≤ d → ∀ i, delta f w (x i) = 0) →
    (∀ w, -(d:ℤ) ≤ ht χ w → ht χ w < 0 → ∀ i, delta f w (y i) = 0) →
    ∀ i, delta f 1 (y i) = 0

theorem Back.mono (h : Back p χ x y d) {D : ℕ} (hd : d ≤ D) : Back p χ x y D :=
  fun f hx hy => h f (fun w _ _ => hx w (by omega) (by omega))
    (fun w _ _ => hy w (by omega) (by omega))

lemma shift_delta {A : Type} [AddCommGroup A] (f : W → A) (a w v : W) :
    delta (fun g => f (a*g)) w v = delta f (a*w) v := by simp only [delta,mul_assoc]

/-- Propagate agreement of two potentials up to a specified height. -/
theorem Back.propagate (h : Back p χ x y d) (f : W → ZMod p) (a D : ℤ)
    (hx : ∀ w, ht χ w ≤ D+d → ∀ i, delta f w (x i) = 0)
    (hy : ∀ w, a-d ≤ ht χ w → ht χ w < a → ∀ i, delta f w (y i) = 0) :
    ∀ w, a-d ≤ ht χ w → ht χ w ≤ D → ∀ i, delta f w (y i) = 0 := by
  intro w hw hD
  generalize hn : (ht χ w - a + d).toNat = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases he : ht χ w < a
    · exact hy w hw he
    have hl := h (fun g => f (w*g))
    simp only [shift_delta,mul_one] at hl
    apply hl
    · intro v _ hv
      apply hx
      rw [ht_mul]
      omega
    · intro v hv hv'
      apply ih _ _ (w*v) _ _ rfl <;> rw [ht_mul] <;> omega

theorem distant {A : Type} [Finite A] (f : ℕ → A) (n : ℕ) :
    ∃ a b, n ≤ a ∧ a+n < b ∧ f a = f b := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨c,hc⟩ : ∃ c, ∀ᶠ a in (l : Filter ℕ), f a = c :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (fun _ => ⟨_,rfl⟩))
  have high (r : ℕ) : ∀ᶠ a in (l : Filter ℕ), r ≤ a :=
    (eventually_ge_atTop r).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a,ha,ea⟩ := ((high n).and hc).exists
  obtain ⟨b,hb,eb⟩ := ((high (a+n+1)).and hc).exists
  exact ⟨a,b,ha,hb,ea.trans eb.symm⟩

variable [Fact p.Prime]

/-- The finite state is an actual table of increments on a band, recorded
as a graph so unused (coset, height) pairs require no choice. -/
theorem repeat_band [Finite Q] [Finite Y] (q : W →* Q) {t : W} (ht₁ : χ t = .ofAdd 1)
    (f : W → ZMod p)
    (fib : ∀ u v : W, q u = q v → χ u = χ v → ∀ b, delta f u b = delta f v b)
    (y : Y → W) (d n : ℕ) :
    ∃ a b : ℕ, n ≤ a ∧ a+n < b ∧
      ∀ w, -(a:ℤ)-d ≤ ht χ w → ht χ w < -(a:ℤ) →
        ∀ i, delta f w (y i) = delta f (t^((a:ℤ)-b)*w) (y i) := by
  let L := ↥(Set.Icc (-(d:ℤ)) 0)
  let data (a : ℕ) : Set (Q × L × Y × ZMod p) :=
    {r | ∃ u : W, q u = r.1 ∧ ht χ u = r.2.1.val ∧
      delta f (t^(-(a:ℤ))*u) (y r.2.2.1) = r.2.2.2}
  obtain ⟨a,b,ha,hb,he⟩ := distant data n
  refine ⟨a,b,ha,hb,fun w hw hw' i => ?_⟩
  let u := t^(a:ℤ)*w
  have hu : ht χ u = (a:ℤ) + ht χ w := by rw [ht_mul,ht_zpow ht₁]
  let l : L := ⟨ht χ u,by constructor <;> omega⟩
  have mem : (q u,l,i,delta f w (y i)) ∈ data a :=
    ⟨u,rfl,rfl,by simp [u]⟩
  rw [he] at mem
  obtain ⟨v,hv,hv',de⟩ := mem
  have eq := fib (t^(-(b:ℤ))*v) (t^(-(b:ℤ))*u)
    (by rw [map_mul,map_mul,show q v = q u from hv])
    (by rw [map_mul,map_mul,ht_inj (show ht χ v = ht χ u from hv')]) (y i)
  have et : t^(-(b:ℤ))*u = t^((a:ℤ)-b)*w := by
    unfold u
    rw [← mul_assoc,← zpow_add,show -(b:ℤ)+a = a-b by omega]
  rw [et] at eq
  exact de.symm.trans eq

omit [Fact p.Prime] in
theorem finite_height (χ : W →* Multiplicative ℤ) (s : Finset W) (D : ℕ) :
    ∃ n : ℕ, D ≤ n ∧ ∀ w ∈ s, ht χ w ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D,le_rfl,by simp⟩
  | @insert w s _ ih =>
    obtain ⟨n,hn,h⟩ := ih
    refine ⟨max n (ht χ w).toNat,by omega,fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl|hv
    · omega
    · have := h _ hv
      omega

/-- The only support estimate needed to cut an outer edge. The x-gradient is
a Kronecker delta everywhere. The y-gradient vanishes throughout the band. -/
def Isolate (p : ℕ) (χ : W →* Multiplicative ℤ) (x : X → W) (y : Y → W)
    (D : ℕ) (z : W) (i : X) : Prop :=
  ∃ f : W → ZMod p,
    (∀ w j, delta f w (x j) = spike p z i w j) ∧
    ∀ w, -(D:ℤ) ≤ ht χ w → ht χ w ≤ D → ∀ j, delta f w (y j) = 0

theorem Back.isolate [Finite Y] (h : Back p χ x y d)
    (cmp : PComparison p (FreeGroup.lift x)) (sep : ResiduallyP p W)
    {t : W} (ht₁ : χ t = .ofAdd 1)
    {D : ℕ} {z : W} (hz : (D:ℤ)+d < ht χ z) (i : X) :
    Isolate p χ x y D z i := by
  classical
  have forTests (s : Finset W) : ∃ g : W → ZMod p,
      (∀ w ∈ s, ∀ j, delta g w (x j) = spike p z i w j) ∧
      ∀ w, -(D:ℤ) ≤ ht χ w → ht χ w ≤ D → ∀ j, delta g w (y j) = 0 := by
    obtain ⟨Q,_,_,hQ,q,hq⟩ := sep.separate z s
    obtain ⟨f,hf,fib⟩ := cylinder_lift cmp hQ q χ z i
    obtain ⟨n,hn,hs⟩ := finite_height χ s D
    obtain ⟨a,b,ha,hb,rep⟩ := repeat_band q ht₁ f fib y d n
    let u := t^((a:ℤ)-b)
    have hu : ht χ u = (a:ℤ)-b := ht_zpow ht₁ _
    let g (w : W) := f w - f (u*w)
    have dg (w v : W) : delta g w v = delta f w v - delta f (u*w) v := by
      simp only [g,delta,mul_assoc]
      abel
    have below (w : W) (hw : ht χ w < ht χ z) (j : X) : delta f w (x j) = 0 := by
      have he : χ w ≠ χ z := fun e => hw.ne (congrArg Multiplicative.toAdd e)
      rw [hf]
      simp [spike,he]
    refine ⟨g,fun w hw j => ?_,fun w hw hw' => ?_⟩
    · have := hs _ hw
      rw [dg,below (u*w) (by rw [ht_mul]; omega),sub_zero,hf]
      have e : (q w,χ w) = (q z,χ z) ↔ w = z :=
        ⟨fun e => hq _ hw (congrArg Prod.fst e),fun e => by rw [e]⟩
      simp only [spike,e]
    · apply h.propagate g (-(a:ℤ)) D _ _ w (by omega) hw'
      · intro v hv j
        rw [dg,below v (by omega),below _ (by rw [ht_mul]; omega),sub_self]
      · intro v h₁ h₂ j
        rw [dg]
        exact sub_eq_zero.mpr (rep _ h₁ h₂ j)
  choose f hx hy using forTests
  obtain ⟨g,hg⟩ := finite_limit f
  have dg := delta_limit _ hg
  refine ⟨g,fun w j => ?_,fun w hw hw' j => ?_⟩
  · obtain ⟨s,hs,he⟩ := ((in_test w).and (dg w (x j))).exists
    exact he.symm.trans (hx _ w hs j)
  · obtain ⟨s,he⟩ := (dg w (y j)).exists
    exact he.symm.trans (hy _ w hw hw' j)

omit [Fact p.Prime] in
theorem Isolate.flip {D : ℕ} {z : W} {i : X} (h : Isolate p χ⁻¹ x y D z i) :
    Isolate p χ x y D z i := by
  obtain ⟨f,hx,hy⟩ := h
  exact ⟨f,hx,fun w _ _ => hy w (by rw [ht_flip]; omega) (by rw [ht_flip]; omega)⟩

end TwoLink.Algebra.Gradient
