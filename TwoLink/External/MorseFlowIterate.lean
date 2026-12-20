module

public import TwoLink.External.MorseFlowStep

/-!
# Iterating the uniform height step

Time subdivision uses one fixed integer on the entire compact band.
Holding the number of steps fixed gives ambient smoothness at both ends.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {G B : X × ℝ → X} {q : X × ℝ} {f : X → ℝ} {d a b : ℝ}

namespace Valid

lemma smooth (h : Valid n f d G B q) : ContMDiffAt (timeModel n) (𝓡 n) ∞ G q :=
  h.self_of_nhds.1

lemma height (h : Valid n f d G B q) : f (G q) = f q.1 + d * q.2 :=
  h.self_of_nhds.2.1

lemma cancel (h : Valid n f d G B q) : B (G q,q.2) = q.1 :=
  h.self_of_nhds.2.2

lemma rescale (s : ℝ) (h : Valid n f d G B (q.1,s * q.2)) :
    Valid n f (d * s) (fun z => G (z.1,s * z.2)) (fun z => B (z.1,s * z.2)) q := by
  let u (z : X × ℝ) := (z.1,s * z.2)
  have hl : ContDiff ℝ ∞ (fun t : ℝ => s*t) := contDiff_const.mul contDiff_id
  have hu : ContMDiff (timeModel n) (timeModel n) ∞ u :=
    fun z => contMDiffAt_fst.prodMk (hl.contDiffAt.contMDiffAt.comp z contMDiffAt_snd)
  filter_upwards [(hu q).continuousAt.eventually h] with z hz
  exact ⟨hz.1.comp z (hu z),by rw [mul_assoc]; exact hz.2.1,hz.2.2⟩

end Valid

def travel (G : X × ℝ → X) (k : ℕ) (q : X × ℝ) := (fun x => G (x,q.2))^[k] q.1

omit [TopologicalSpace X] in
lemma travel_succ (G : X × ℝ → X) (k : ℕ) (q : X × ℝ) :
    travel G (k+1) q = G (travel G k q,q.2) :=
  Function.iterate_succ_apply' _ _ _

omit [TopologicalSpace X] in
lemma travel_succ_first (G : X × ℝ → X) (k : ℕ) (q : X × ℝ) :
    travel G (k+1) q = travel G k (G q,q.2) :=
  Function.iterate_succ_apply _ _ _

lemma Valid.travel_succ_step {k : ℕ}
    (h : Valid n f (k*d) (travel G k) (travel B k) q)
    (hs : Valid n f d G B (travel G k q,q.2)) :
    Valid n f (((k+1 : ℕ) : ℝ)*d) (travel G (k+1)) (travel B (k+1)) q := by
  let u (z : X × ℝ) := (travel G k z,z.2)
  have hu : ContMDiffAt (timeModel n) (timeModel n) ∞ u q := h.smooth.prodMk contMDiffAt_snd
  filter_upwards [h,hu.continuousAt.eventually hs] with z hz hz'
  refine ⟨?_,?_,?_⟩
  · have hd : ContMDiffAt (timeModel n) (timeModel n) ∞ u z := hz.1.prodMk contMDiffAt_snd
    exact (hz'.1.comp z hd).congr_of_eventuallyEq (Eventually.of_forall (travel_succ G k))
  · rw [travel_succ]
    have he : f (G (travel G k z,z.2)) = f (travel G k z) + d * z.2 := hz'.2.1
    rw [he,hz.2.1,Nat.cast_add,Nat.cast_one]
    ring
  · have he : B (G (travel G k z,z.2),z.2) = travel G k z := hz'.2.2
    rw [travel_succ G,travel_succ_first B]
    exact (congrArg (fun x => travel B k (x,z.2)) he).trans hz.2.2

lemma valid_travel (N : ℕ)
    (h : ∀ k : ℕ, k < N → ∀ x, f x = f q.1 + k*d*q.2 → Valid n f d G B (x,q.2)) :
    Valid n f (N*d) (travel G N) (travel B N) q := by
  induction N with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact Eventually.of_forall fun z =>
      ⟨contMDiffAt_fst,by simp [travel],by simp [travel]⟩
  | succ k ih =>
    have h₁ := ih fun l hl => h l (Nat.lt_succ_of_lt hl)
    exact h₁.travel_succ_step (h k (Nat.lt_succ_self _) _ h₁.height)

def journey (G : X × ℝ → X) (N : ℕ) (q : X × ℝ) :=
  travel G N (q.1,(N:ℝ)⁻¹ * q.2)

omit [TopologicalSpace X] in
lemma journey_zero (N : ℕ) {x : X} (h : G (x,0) = x) : journey G N (x,0) = x := by
  rw [journey,mul_zero]
  exact iterate_fixed h N

lemma valid_journey (N : ℕ) (hN : 0 < (N:ℝ))
    (h : ∀ x, f x ∈ Icc a b → Valid n f d G B (x,(N:ℝ)⁻¹ * q.2))
    (hx : f q.1 ∈ Icc a b) (ht : f q.1 + d * q.2 ∈ Icc a b) :
    Valid n f d (journey G N) (journey B N) q := by
  have h₁ : Valid n f (N*d) (travel G N) (travel B N) (q.1,(N:ℝ)⁻¹*q.2) := by
    apply valid_travel
    intro k hk x he
    have hle : (k:ℝ) ≤ N := by exact_mod_cast hk.le
    have hu : 0 ≤ (k:ℝ) / N := by positivity
    have hv : 0 ≤ 1 - (k:ℝ) / N := sub_nonneg.mpr ((div_le_one hN).mpr hle)
    have hh := convex_Icc a b hx ht hv hu (sub_add_cancel _ _)
    apply h x
    rw [he]
    convert hh using 1
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  have he : (N:ℝ)*d * (N:ℝ)⁻¹ = d := by
    rw [mul_comm _ d,mul_assoc,mul_inv_cancel₀ hN.ne',mul_one]
  have hv := Valid.rescale (q := q) (N:ℝ)⁻¹ h₁
  rw [he] at hv
  exact hv

end TwoLink.External.Morse
