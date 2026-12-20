module

public import TwoLink.External.EngulfSweepRegular
public import TwoLink.External.EngulfSweepArc
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Bidirectional engulfing along a ruled surface

A smooth embedded family of affine intervals can be traversed in either
direction. If only finitely many nonconstant intervals meet the protected
set, first cover each of them using the result in dimension one. For a
one-dimensional base the transversality step gives no such intervals.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Filter Topology Function Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {p : ℕ} {K : Set X} {B : Set (E p)} {h : E p → ℝ}

lemma thin_image (hp : p = 1 ∨ p = 2) {f : E p → X} (hb : IsCompact B)
    (hs : ∀ x ∈ B, ContMDiffAt (𝓡 p) (𝓡 5) ∞ f x) :
    Thin (f '' B) := by
  rcases hp with rfl|rfl
  · let i := fun x : E 1 => WithLp.toLp 2 (fun _ : Fin 2 => x 0)
    let q := fun x : E 2 => WithLp.toLp 2 (fun _ : Fin 1 => x 0)
    have hc : ContDiff ℝ ∞ i :=
      by rw [contDiff_piLp]; intro _; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    have hd : ContDiff ℝ ∞ q :=
      by rw [contDiff_piLp]; intro _; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have he : LeftInverse q i := by
      intro x
      apply PiLp.ext
      intro j
      rw [Subsingleton.elim j 0]
    rw [show f '' B = (f ∘ q) '' (i '' B) by rw [image_image]; simp only [comp_apply,he _]]
    apply Thin.piece _ (hb.image hc.continuous)
    rintro _ ⟨x,hx,rfl⟩
    exact (show ContMDiffAt (𝓡 1) (𝓡 5) ∞ f (q (i x)) by rw [he x]; exact hs x hx).comp _
      (hd.contMDiff _)
  · exact Thin.piece _ hb hs

def Hits (e : Cell X) (K : Set X) (B : Set (E p)) (h : E p → ℝ)
    (F : E p × ℝ → E 5) : Set (E p) :=
  {x ∈ B | 0 < h x ∧ ∃ t ∈ Icc 0 (h x), e.map (F (x,t)) ∈ K}

def Few (S : Set (E p)) : Prop := S.Finite ∧ (p = 1 → S = ∅)

lemma Few.mono {S T : Set (E p)} (h : Few S) (ht : T ⊆ S) : Few T :=
  ⟨h.1.subset ht,fun he => eq_empty_of_subset_empty (h.2 he ▸ ht)⟩

variable [T2Space X]

lemma finite_arcs (h₀ : AddPoint X) (h₁ : AddPlate 1 X)
    (hk : Thin K) (A : Cell X) (ha : K ⊆ range A.map)
    {S : Set (E p)} (hf : S.Finite) (g : ∀ x ∈ S, Arc X) (hb : ∀ x ∈ S, 0 ≤ h x) :
    ∃ C : Cell X, K ∪ (⋃ x : S, (g x x.property).f '' Icc 0 (h x)) ⊆ range C.map := by
  let T := fun x : S => (g x x.property).f '' Icc 0 (h x)
  let := hf.fintype
  suffices ∀ D : Finset S, ∃ C : Cell X, K ∪ (⋃ x ∈ D, T x) ⊆ range C.map by
    simpa [T] using this Finset.univ
  classical
  intro D
  induction D using Finset.induction_on with
  | empty => exact ⟨A,by simpa⟩
  | @insert x D hx ih =>
    obtain ⟨C,hc⟩ := ih
    have ht : Thin (⋃ x ∈ D, T x) := by
      rw [show (⋃ x ∈ D, T x) = (⋃ x : D, T x) from (iUnion_subtype (fun x => x ∈ D) (fun x => T x.val)).symm]
      exact Thin.iUnion fun x => (g _ x.val.property).thin _ _
    simpa only [Finset.set_biUnion_insert,union_assoc,union_comm (T x)] using
      (g _ x.property).engulf h₀ h₁ (hk.union ht) C hc (hb _ x.property)

theorem Family.engulf (P : Family B) (e : Cell X) (h₀ : AddPoint X)
    (h₁ : p = 2 → AddPlate 1 X) (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (A : Cell X) (ha : K ⊆ range A.map)
    (hs : ∀ x ∈ B, ContDiffAt ℝ ∞ (fun y => P.F (y,0)) x)
    (hm : ∀ x ∈ B, e.map (P.F (x,0)) ∈ range A.map)
    (hf : Few (Hits e K B P.h P.F)) :
    ∃ C : Cell X, K ⊆ range C.map ∧ ∀ x ∈ B, e.map (P.F (x,P.h x)) ∈ range C.map := by
  let S := Hits e K B P.h P.F
  let u := fun x => e.map (P.F (x,0))
  have prep : ∃ D : Cell X, K ⊆ range D.map ∧ (∀ x ∈ B, u x ∈ range D.map) ∧
      ∀ x ∈ S, ∀ t ∈ Icc 0 (P.h x), e.map (P.F (x,t)) ∈ range D.map := by
    rcases hp with h|h
    · exact ⟨A,ha,hm,fun x hx => False.elim (notMem_empty x ((hf.2 h) ▸ hx))⟩
    have ht : Thin (u '' B) := thin_image (Or.inr h) P.compact
      fun x hx => (e.regular _).contMDiffAt.comp x (hs x hx).contMDiffAt
    have hu : u '' B ⊆ range A.map := by rintro _ ⟨x,hx,rfl⟩; exact hm _ hx
    let v := fun x => P.V (P.F (x,0))
    have he (x) (hx : x ∈ B) (t : ℝ) : P.F (x,0) + t • v x = P.F (x,t) := by
      simpa [v] using P.shift x hx 0 (by constructor <;> norm_num) (-t)
    have hv (x : E p) (hx : x ∈ S) : v x ≠ 0 := by
      intro hn
      have hl := he x hx.1 1
      rw [hn,smul_zero,add_zero] at hl
      have h01 : ((x,0) : E p × ℝ) = (x,1) :=
        P.inj ⟨hx.1,by constructor <;> norm_num⟩ ⟨hx.1,by constructor <;> norm_num⟩ hl
      exact zero_ne_one (congrArg Prod.snd h01)
    let g := fun x (hx : x ∈ S) => line e (P.F (x,0)) (v x) (hv x hx)
    obtain ⟨D,hd⟩ := finite_arcs h₀ (h₁ h) (hk.union ht) A (union_subset ha hu)
      hf.1 g (h := P.h) (fun x _ => (P.bh x).1)
    refine ⟨D,fun x hx => hd (Or.inl (Or.inl hx)),fun x hx =>
      hd (Or.inl (Or.inr (mem_image_of_mem _ hx))),?_⟩
    exact fun x hx t ht => hd (Or.inr (mem_iUnion.mpr
      ⟨⟨x,hx⟩,t,ht,congrArg e.map (he x hx.1 t)⟩))
  obtain ⟨D,hd,hu,he⟩ := prep
  obtain ⟨C,hc,hb⟩ := P.push e D hk.compact hd hu (by
    intro x hx t ht h t' ht'
    rcases (P.bh x).1.eq_or_lt with h0|h0
    · have ht0 := le_antisymm (ht'.2.trans h0.ge) ht'.1
      rw [ht0]
      exact hu _ hx
    · exact he x ⟨hx,h0,t,ht,h⟩ _ ht')
  exact ⟨C,hc,fun x hx => hb _ hx _ ⟨(P.bh x).1,le_rfl⟩⟩


def wide (B : Set (E p)) := B ×ˢ Icc (-1:ℝ) 2

def affine (u w : E p → E 5) (z : E p × ℝ) := u z.1 + z.2 • w z.1

@[simp]
lemma affine_zero (u w : E p → E 5) (x : E p) : affine u w (x,0) = u x := by
  simp [affine]

/-- Height of each interval. -/
structure Height (p : ℕ) where
  h : E p → ℝ
  smooth : ContDiff ℝ ∞ h
  bound : ∀ x, h x ∈ Icc 0 1

/-- The wider strip is used for the small extensions behind either end. -/
structure Sheet (B : Set (E p)) (u w : E p → E 5) : Prop where
  compact : IsCompact B
  smooth : ∀ x ∈ B, ∀ᶠ a in 𝓝 x, ContDiffAt ℝ ∞ w a
  regular : Regular (affine u w) (wide B)

namespace Sheet

variable {u w : E p → E 5} (R : Sheet B u w) (H : Height p)

include R in
theorem velocity : ∃ V : E 5 → E 5, ContDiff ℝ ∞ V ∧
    ∀ z ∈ wide B, V (affine u w z) = w z.1 := by
  apply R.regular.extend (R.compact.prod isCompact_Icc) (w := fun z => w z.1)
  intro z hz
  exact (continuousAt_fst.eventually (R.smooth _ hz.1)).mono
    fun y hy => hy.comp y contDiffAt_fst

include R in
theorem forward : ∃ P : Family B, P.h = H.h ∧ P.F = affine u w := by
  obtain ⟨V,hV,h⟩ := R.velocity
  have hs : strip B ⊆ wide B :=
    prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by norm_num))
  refine ⟨⟨R.compact,H.h,H.smooth.continuous,H.bound,affine u w,R.regular.cont.mono hs,
    R.regular.1.mono hs,V,hV,?_⟩,rfl,rfl⟩
  intro x hx t ht δ
  rw [h _ (hs (a := (x,t)) ⟨hx,ht⟩)]
  simp [affine,sub_smul,add_sub_assoc]

include R in
theorem backward : ∃ P : Family B, P.h = H.h ∧
    P.F = fun z => affine u w (z.1,H.h z.1-z.2) := by
  obtain ⟨V,hV,h⟩ := R.velocity
  let r (z : E p × ℝ) := (z.1,H.h z.1-z.2)
  have hc : Continuous r :=
    continuous_fst.prodMk ((H.smooth.continuous.comp continuous_fst).sub continuous_snd)
  have hs : MapsTo r (strip B) (wide B) := by
    intro z hz
    refine ⟨hz.1,?_⟩
    change H.h z.1 - z.2 ∈ Icc (-1:ℝ) 2
    have ht := H.bound z.1
    constructor <;> linarith [hz.2.1,hz.2.2,ht.1,ht.2]
  have hi : Injective r := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have he' : x = y := congrArg Prod.fst he
    subst y
    have : H.h x - a = H.h x - b := congrArg Prod.snd he
    exact Prod.ext rfl (show a = b by linarith)
  refine ⟨⟨R.compact,H.h,H.smooth.continuous,H.bound,affine u w ∘ r,
    R.regular.cont.comp hc.continuousOn hs,R.regular.1.comp hi.injOn hs,
    -V,hV.neg,?_⟩,rfl,rfl⟩
  intro x hx t ht δ
  rw [comp_apply,Pi.neg_apply,h _ (hs (x := (x,t)) ⟨hx,ht⟩)]
  simp [r,affine,sub_sub_eq_add_sub,sub_smul,add_smul]
  abel

include R in
theorem slide (e : Cell X) (h₀ : AddPoint X)
    (h₁ : p = 2 → AddPlate 1 X) (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (hf : Few (Hits e K B H.h (affine u w))) :
    (∃ A : Cell X, K ⊆ range A.map ∧ ∀ x ∈ B, e.map (u x) ∈ range A.map) ↔
    (∃ A : Cell X, K ⊆ range A.map ∧
      ∀ x ∈ B, e.map (affine u w (x,H.h x)) ∈ range A.map) := by
  constructor
  · rintro ⟨A,ha,hm⟩
    obtain ⟨P,hp',he⟩ := R.forward H
    have hs (x) (hx : x ∈ B) : ContDiffAt ℝ ∞ (fun y => P.F (y,0)) x := by
      rw [he]
      have hv := (R.regular.2 (x,0) ⟨hx,by constructor <;> norm_num⟩).1.self_of_nhds
      exact hv.comp x (f := fun y => (y,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)
    simpa only [hp',he] using P.engulf e h₀ h₁ hp hk A ha hs
      (by simpa only [he,affine_zero]) (by rwa [hp',he])
  · rintro ⟨A,ha,hm⟩
    obtain ⟨P,hp',he⟩ := R.backward H
    have hs (x) (hx : x ∈ B) : ContDiffAt ℝ ∞ (fun y => P.F (y,0)) x := by
      rw [he]
      simp only [sub_zero]
      have ht := H.bound x
      have hv := (R.regular.2 (x,H.h x)
        ⟨hx,by constructor <;> linarith [ht.1,ht.2]⟩).1.self_of_nhds
      exact hv.comp x (f := fun y => (y,H.h y)) (contDiffAt_id.prodMk H.smooth.contDiffAt)
    have hf' : Few (Hits e K B P.h P.F) := by
      rw [hp',he]
      apply hf.mono
      rintro x ⟨hx,hh,t,ht,ht'⟩
      exact ⟨hx,hh,H.h x - t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,ht'⟩
    simpa only [hp',he,sub_self,affine_zero] using
      P.engulf e h₀ h₁ hp hk A ha hs (by simpa only [he,sub_zero]) hf'

end Sheet
end TwoLink.External.Engulf.Sweep
