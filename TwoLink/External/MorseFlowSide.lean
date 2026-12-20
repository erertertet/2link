module

public import TwoLink.External.MorseFlowWall

/-!
# Iterated height shifts on one side of the wall
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {G B : X × ℝ → X} {q : X × ℝ} {f : X → ℝ} {d a b : ℝ} {S : Set X}

def Routed (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (S : Set X) (d : ℝ) (G B : X × ℝ → X) (q : X × ℝ) : Prop :=
  Valid n f d G B q ∧ Preserves S G q

namespace Routed

lemma mem (h : Routed n f S d G B q) (hx : q.1 ∈ S) : G q ∈ S :=
  h.2.self_of_nhds.mpr hx

lemma rescale (s : ℝ) (h : Routed n f S d G B (q.1,s * q.2)) :
    Routed n f S (d*s) (fun z => G (z.1,s*z.2)) (fun z => B (z.1,s*z.2)) q := by
  have hu : Continuous (fun z : X × ℝ => (z.1,s*z.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  exact ⟨h.1.rescale s,hu.continuousAt.eventually h.2⟩

lemma travel_succ_step {k : ℕ}
    (h : Routed n f S (k*d) (travel G k) (travel B k) q)
    (hs : Routed n f S d G B (travel G k q,q.2)) :
    Routed n f S (((k+1:ℕ):ℝ)*d) (travel G (k+1)) (travel B (k+1)) q := by
  have hu := h.1.smooth.continuousAt.prodMk continuousAt_snd
  refine ⟨h.1.travel_succ_step hs.1,?_⟩
  filter_upwards [hu.eventually hs.2,h.2] with z hz hz'
  rw [travel_succ]
  exact hz.trans hz'

end Routed

lemma routed_travel (N : ℕ) (hx : q.1 ∈ S)
    (h : ∀ k : ℕ, k < N → ∀ x ∈ S, f x = f q.1 + k*d*q.2 → Routed n f S d G B (x,q.2)) :
    Routed n f S (N*d) (travel G N) (travel B N) q := by
  induction N with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨Eventually.of_forall fun z =>
      ⟨contMDiffAt_fst,by simp [travel],by simp [travel]⟩,Eventually.of_forall fun _ => Iff.rfl⟩
  | succ k ih =>
    have h₁ := ih fun l hl => h l (Nat.lt_succ_of_lt hl)
    exact h₁.travel_succ_step (h k (Nat.lt_succ_self _) _ (h₁.mem hx) h₁.1.height)

lemma along_subdivision {x t : ℝ} {N k : ℕ} (hN : 0 < (N:ℝ)) (hk : k ≤ N)
    (hx : x ∈ Icc a b) (ht : x + d*t ∈ Icc a b) :
    x + k*d*((N:ℝ)⁻¹*t) ∈ Icc a b := by
  have hle : (k:ℝ) ≤ N := by exact_mod_cast hk
  have hu : 0 ≤ (k:ℝ)/N := by positivity
  have hv : 0 ≤ 1 - (k:ℝ)/N := sub_nonneg.mpr ((div_le_one hN).mpr hle)
  have hh := convex_Icc a b hx ht hv hu (sub_add_cancel _ _)
  convert hh using 1
  simp only [smul_eq_mul,div_eq_mul_inv]
  ring

lemma routed_journey (N : ℕ) (hN : 0 < (N:ℝ))
    (h : ∀ x ∈ band f S a b, Routed n f S d G B (x,(N:ℝ)⁻¹ * q.2))
    (hx : q.1 ∈ band f S a b) (ht : f q.1 + d * q.2 ∈ Icc a b) :
    Routed n f S d (journey G N) (journey B N) q := by
  have h₁ : Routed n f S (N*d) (travel G N) (travel B N) (q.1,(N:ℝ)⁻¹*q.2) := by
    apply routed_travel (q := (q.1,(N:ℝ)⁻¹*q.2)) N hx.1
    intro k hk x hs he
    apply h x
    exact ⟨hs,by rw [mem_preimage,he]; exact along_subdivision hN hk.le hx.2 ht⟩
  have he : (N:ℝ)*d * (N:ℝ)⁻¹ = d := by
    rw [mul_comm _ d,mul_assoc,mul_inv_cancel₀ hN.ne',mul_one]
  have hv := Routed.rescale (q := q) (N:ℝ)⁻¹ h₁
  rw [he] at hv
  exact hv

structure ProductOn (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (f : X → ℝ) (S : Set X) (a b : ℝ) where
  go : X × ℝ → X
  back : X × ℝ → X
  center : ∀ x ∈ band f S a b, go (x,0) = x
  forward : ∀ x ∈ band f S a b, ∀ t, f x + t ∈ Icc a b → Routed n f S 1 go back (x,t)
  reverse : ∀ x ∈ band f S a b, ∀ t, f x - t ∈ Icc a b → Routed n f S (-1) back go (x,t)

namespace WallModel

variable {W : WallModel n f S a b} {T : Step n f (band f S a b)}

theorem Compatible.product (H : W.Compatible T) :
    ∃ (P : ProductOn n f S a b) (N : ℕ), 0 < (N:ℝ) ∧
      (∀ t : ℝ, |t| ≤ |b-a| → |(N:ℝ)⁻¹ * t| < T.radius) ∧ P.go = journey T.go N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|b-a| / T.radius)
  have h₁ := lt_of_le_of_lt (div_nonneg (abs_nonneg _) T.pos.le) hN
  have hn (t : ℝ) (ht : |t| ≤ |b-a|) : |(N:ℝ)⁻¹ * t| < T.radius := by
    rw [mul_comm,← div_eq_mul_inv,abs_div,abs_of_pos h₁,div_lt_iff₀ h₁,mul_comm]
    exact ht.trans_lt ((div_lt_iff₀ T.pos).mp hN)
  refine ⟨⟨journey T.go N,journey T.back N,
    fun x hx => journey_zero N (T.center x hx),?_,?_⟩,N,h₁,hn,rfl⟩
  · intro x hx t ht
    have hs : |(N:ℝ)⁻¹ * t| < T.radius := by
      apply hn t
      apply le_trans _ (le_abs_self _)
      rw [abs_le]
      constructor <;> linarith [hx.2.1,hx.2.2,ht.1,ht.2]
    exact routed_journey N h₁ (fun y hy => ⟨T.forward y hy _ hs,H.go_side y hy _ hs⟩)
      hx (by simpa using ht)
  intro x hx t ht
  have hs : |(N:ℝ)⁻¹ * t| < T.radius := by
    apply hn t
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [hx.2.1,hx.2.2,ht.1,ht.2]
  exact routed_journey N h₁ (fun y hy => ⟨T.reverse y hy _ hs,H.back_side y hy _ hs⟩)
    hx (by simpa [sub_eq_add_neg] using ht)

end WallModel

end TwoLink.External.Morse
