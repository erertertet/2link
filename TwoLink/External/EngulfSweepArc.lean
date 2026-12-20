module

public import TwoLink.External.EngulfSweepPoint
public import TwoLink.External.EngulfSweepBox
import Mathlib.Topology.UnitInterval

/-!
# Adding a straight interval with arbitrary intersections

Subdivide the interval into pieces which are either covered already or
miss the protected set. Reserve covered pieces before handling the others.
Only engulfing of points and one-dimensional plates is used.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Function Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {K : Set X} {a b : ℝ}

structure Arc (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] where
  f : ℝ → X
  hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡 5) ∞ f
  hi : Injective f
  hr : ∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 5) f t)

namespace Arc

variable (g : Arc X)

lemma thin (a b : ℝ) : Thin (g.f '' Icc a b) := by
  let P : E 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let i := fun x : ℝ => WithLp.toLp 2 (fun _ : Fin 2 => x)
  have hc : Continuous i := (PiLp.continuous_toLp _ _).comp (continuous_pi fun _ => continuous_id)
  have he : g.f '' Icc a b = (g.f ∘ P) '' (i '' Icc a b) := by rw [image_image]; rfl
  rw [he]
  exact Thin.piece _ (isCompact_Icc.image hc) fun _ _ =>
    (g.hs _).comp _ (P.contDiff.contMDiff _)

lemma edge (h : AddPlate 1 X) (hk : Thin K) (A : Cell X) (ha : K ⊆ range A.map)
    (hab : a < b) (h₀ : g.f a ∈ range A.map) (h₁ : g.f b ∈ range A.map)
    (hd : Disjoint (g.f '' Ioo a b) K) :
    ∃ C : Cell X, K ∪ g.f '' Icc a b ⊆ range C.map := by
  let P : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c := (b+a)/2
  let r := (b-a)/2
  have hr : 0 < r := by unfold r; linarith
  let W := r • P
  have hw : Injective W := by
    intro x y he
    change r * x 0 = r * y 0 at he
    apply PiLp.ext
    intro i
    rw [Subsingleton.elim i 0]
    exact mul_left_cancel₀ hr.ne' he
  let q : E 1 → ℝ := fun x => c + W x
  have hq : ContDiff ℝ ∞ q := contDiff_const.add W.contDiff
  have hqi : Injective q := by
    intro x y he
    exact hw (add_left_cancel he)
  have hq' (x : E 1) : Injective (mfderiv (𝓡 1) 𝓘(ℝ,ℝ) q x) := by
    rw [mfderiv_eq_fderiv,(W.hasFDerivAt.const_add c).fderiv]
    exact (NormedSpace.fromTangentSpace _).symm.injective.comp
      (hw.comp (NormedSpace.fromTangentSpace _).injective)
  have hfi (x : E 1) : Injective (mfderiv (𝓡 1) (𝓡 5) (g.f ∘ q) x) := by
    rw [mfderiv_comp x ((g.hs _).mdifferentiableAt (by simp))
      ((hq.contMDiff x).mdifferentiableAt (by simp))]
    exact (g.hr _).comp (hq' _)
  have hf : (g.f ∘ q) '' frontier (box 1) ⊆ range A.map := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := (box_frontier.mp hx).2
    rw [Subsingleton.elim i 0] at hi
    change g.f (c + r * x 0) ∈ range A.map
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi with he|he
    · rw [he,show c+r*1=b by unfold c r; ring]
      exact h₁
    · rw [he,show c+r*(-1)=a by unfold c r; ring]
      exact h₀
  have hdis : Disjoint ((g.f ∘ q) '' interior (box 1)) K := by
    refine hd.mono_left ?_
    rintro _ ⟨x,hx,rfl⟩
    have hx' := abs_lt.mp (box_inside.mp hx 0)
    refine ⟨q x,?_,rfl⟩
    change c + r * x 0 ∈ Ioo a b
    constructor
    · calc
        a = c + r * (-1) := by unfold c r; ring
        _ < _ := by gcongr; exact hx'.1
    · calc
        c + r * x 0 < c + r * 1 := by gcongr; exact hx'.2
        _ = b := by unfold c r; ring
  obtain ⟨C,hc⟩ := h K hk A ha (g.f ∘ q)
    (fun x => (g.hs _).comp x (hq.contMDiff _)) hfi (g.hi.comp hqi) hf hdis
  refine ⟨C,Subset.trans (union_subset_union_right K ?_) hc⟩
  rintro _ ⟨t,ht,rfl⟩
  let x := WithLp.toLp 2 (fun _ : Fin 1 => (t-c)/r)
  refine ⟨x,?_,?_⟩
  · intro i
    change |(t-c)/r| ≤ 1
    rw [abs_le,le_div_iff₀ hr,div_le_iff₀ hr]
    unfold c r
    constructor <;> linarith [ht.1,ht.2]
  · change g.f (c+r*((t-c)/r)) = g.f t
    rw [mul_div_cancel₀ _ hr.ne',add_sub_cancel]


lemma point (x : X) : Thin {x} := by
  simpa using Thin.piece (fun _ => x) (isCompact_singleton (x := (0:E 2)))
    (fun _ _ => contMDiffAt_const)

lemma edge_of_disjoint (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (hk : Thin K)
    (A : Cell X) (ha : K ⊆ range A.map) (hab : a ≤ b)
    (hd : Disjoint (g.f '' Ioo a b) K) :
    ∃ C : Cell X, K ∪ g.f '' Icc a b ⊆ range C.map := by
  obtain ⟨B,hb⟩ := h₀ K hk A ha (g.f a)
  rcases hab.eq_or_lt with rfl|hl
  · simpa using (show ∃ C : Cell X, K ∪ {g.f a} ⊆ range C.map from ⟨B,hb⟩)
  obtain ⟨D,hd'⟩ := h₀ _ (hk.union (point _)) B hb (g.f b)
  have hdis : Disjoint (g.f '' Ioo a b) (K ∪ {g.f a} ∪ {g.f b}) := by
    rw [disjoint_union_right,disjoint_union_right]
    refine ⟨⟨hd,disjoint_singleton_right.mpr ?_⟩,disjoint_singleton_right.mpr ?_⟩
    · rintro ⟨t,ht,he⟩
      exact ht.1.ne' (g.hi he)
    · rintro ⟨t,ht,he⟩
      exact ht.2.ne (g.hi he)
  obtain ⟨C,hc⟩ := g.edge h₁ ((hk.union (point _)).union (point _)) D hd' hl
    (hd' (Or.inl (Or.inr rfl))) (hd' (Or.inr rfl)) hdis
  exact ⟨C,(union_subset_union_left _ (fun _ h => Or.inl (Or.inl h))).trans hc⟩

lemma chain (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (hk : Thin K)
    (A : Cell X) (ha : K ⊆ range A.map) (t : ℕ → ℝ) (ht : Monotone t)
    (hu : ∀ n, g.f '' Icc (t n) (t (n+1)) ⊆ range A.map ∨
      Disjoint (g.f '' Ioo (t n) (t (n+1))) K) (m : ℕ) :
    ∃ C : Cell X, K ∪ g.f '' Icc (t 0) (t m) ⊆ range C.map := by
  induction m generalizing t K A with
  | zero => simpa using h₀ _ hk A ha (g.f (t 0))
  | succ m ih =>
    have he : Icc (t 0) (t (m+1)) = Icc (t 0) (t 1) ∪ Icc (t 1) (t (m+1)) :=
      (Icc_union_Icc_eq_Icc (ht (by omega)) (ht (by omega))).symm
    rw [he,image_union]
    rcases hu 0 with h|h
    · rw [← union_assoc]
      apply ih (hk.union (g.thin _ _)) A (union_subset ha h)
        (fun n => t (n+1)) (fun _ _ l => ht (Nat.succ_le_succ l))
      intro n
      refine (hu (n+1)).imp_right fun hd => disjoint_union_right.mpr ⟨hd,?_⟩
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      have := g.hi he
      exact not_lt_of_ge (hy.2.trans (ht (by omega : 1 ≤ n+1))) (this.symm ▸ hx.1)
    · obtain ⟨B,hb⟩ := ih hk A ha (fun n => t (n+1))
        (fun _ _ l => ht (Nat.succ_le_succ l)) (fun n => hu (n+1))
      have hd : Disjoint (g.f '' Ioo (t 0) (t 1)) (K ∪ g.f '' Icc (t 1) (t (m+1))) := by
        refine disjoint_union_right.mpr ⟨h,disjoint_left.mpr ?_⟩
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
        have := g.hi he
        exact not_lt_of_ge hy.1 (this.symm ▸ hx.2)
      rw [union_comm (g.f '' _),← union_assoc]
      exact g.edge_of_disjoint h₀ h₁ (hk.union (g.thin _ _)) B hb (ht (by omega)) hd

variable [T2Space X]

theorem engulf (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (hk : Thin K)
    (A : Cell X) (ha : K ⊆ range A.map) (hab : a ≤ b) :
    ∃ C : Cell X, K ∪ g.f '' Icc a b ⊆ range C.map := by
  let f := fun t : Icc a b => g.f t
  let c : Bool → Set (Icc a b) := fun i => if i then f ⁻¹' range A.map else f ⁻¹' Kᶜ
  have hc : Continuous f := g.hs.continuous.comp continuous_subtypeVal
  have hop : ∀ i, IsOpen (c i)
    | true => A.open_range.preimage hc
    | false => hk.compact.isClosed.isOpen_compl.preimage hc
  have hcov : univ ⊆ ⋃ i, c i := by
    intro z _
    apply mem_iUnion.mpr
    by_cases hz : f z ∈ K
    · exact ⟨true,ha hz⟩
    · exact ⟨false,hz⟩
  obtain ⟨t,h0,ht,⟨m,hm⟩,hr⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hop hcov
  rw [show Icc a b = Icc (t 0).val (t m).val from congrArg₂ Icc h0.symm (hm m le_rfl).symm]
  apply g.chain h₀ h₁ hk A ha (fun n => (t n).val) (fun _ _ h => ht h) _ m
  intro n
  obtain ⟨i,hi⟩ := hr n
  have h (u : ℝ) (hu : u ∈ Icc (t n).val (t (n+1)).val) :
      (⟨u,⟨(t n).property.1.trans hu.1,hu.2.trans (t (n+1)).property.2⟩⟩ : Icc a b) ∈ c i :=
    hi hu
  cases i
  · right
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact h u (Ioo_subset_Icc_self hu)
  · left
    rintro _ ⟨u,hu,rfl⟩
    exact h u hu

end Arc

def line (e : Cell X) (z v : E 5) (hv : v ≠ 0) : Arc X := by
  let W := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let q := fun t : ℝ => z + W t
  have hw : Injective W := fun _ _ h => smul_left_injective ℝ hv h
  have hc : ContDiff ℝ ∞ q := contDiff_const.add W.contDiff
  refine ⟨e.map ∘ q,(e.regular.contMDiff.comp hc.contMDiff),
    e.inj.comp (fun _ _ h => hw (add_left_cancel h)),fun t => ?_⟩
  have hq : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 5) q t) := by
    rw [mfderiv_eq_fderiv,(W.hasFDerivAt.const_add z).fderiv]
    exact (NormedSpace.fromTangentSpace _).symm.injective.comp
      (hw.comp (NormedSpace.fromTangentSpace _).injective)
  rw [mfderiv_comp t ((e.regular _).contMDiffAt.mdifferentiableAt (by simp))
    ((hc.contMDiff _).mdifferentiableAt (by simp))]
  exact ((e.regular _).isDiffImmersionAt (by simp)).mfderiv_injective.comp hq

end TwoLink.External.Engulf.Sweep
