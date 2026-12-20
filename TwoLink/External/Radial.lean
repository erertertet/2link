module

public import TwoLink.Ambient.Balls
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# From product fillings to fillings in the standard ball

On the region t < 1 the map (v,t) ↦ (1-t)v has two smooth
coordinate recoveries, normalization and one minus the norm.
They prove injectivity and injectivity of the differential.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Radial

open Manifold
open scoped ContDiff Manifold Topology

def cap (p : Sphere 4 × ℝ) : E 5 := (1 - p.2) • (p.1 : E 5)

lemma radius (p : Sphere 4 × ℝ) (ht : p.2 < 1) : ‖cap p‖ = 1-p.2 := by
  have hu : ‖(p.1 : E 5)‖ = 1 := by simp
  rw [cap,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht)]

def direction (y : E 5) : E 5 := ‖y‖⁻¹ • y

lemma recover (p : Sphere 4 × ℝ) (h : p.2 < 1) : direction (cap p) = (p.1 : E 5) := by
  rw [direction,radius p h,cap,inv_smul_smul₀ (sub_pos.mpr h).ne']

lemma injOn : Set.InjOn cap {p | p.2 < 1} := by
  intro p hp q hq eq
  exact Prod.ext (Subtype.ext ((recover p hp).symm.trans
    ((congrArg direction eq).trans (recover q hq)))) (sub_right_injective
      ((radius p hp).symm.trans ((congrArg norm eq).trans (radius q hq))))

local instance : Fact (Module.finrank ℝ (E 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {d : E 3 → Sphere 4 × ℝ} {x : E 3}

lemma smooth (hd : ContMDiffAt (𝓡 3) ((𝓡 4).prod (𝓘(ℝ, ℝ))) ∞ d x) :
    ContDiffAt ℝ ∞ (cap ∘ d) x := by
  have h₁ : ContDiffAt ℝ ∞ (fun z => (d z).1.val) x :=
    ((contMDiff_coe_sphere (n := 4) (E := E 5) (m := ∞) (d x).1).comp x hd.fst).contDiffAt
  exact (contDiffAt_const.sub hd.snd.contDiffAt).smul h₁

lemma differential {f : E 3 → E 5} (hf : ContDiffAt ℝ ∞ f x)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E 3 → F} {b : E 5 → F} (hb : ContDiffAt ℝ ∞ b (f x))
    (he : b ∘ f =ᶠ[𝓝 x] a) {v w : E 3} (h : fderiv ℝ f x v = fderiv ℝ f x w) :
    fderiv ℝ a x v = fderiv ℝ a x w := by
  rw [← he.fderiv_eq,fderiv_comp x (hb.differentiableAt (by simp))
    (hf.differentiableAt (by simp))]
  exact congrArg (fderiv ℝ b (f x)) h

lemma immersion (hd : ContMDiffAt (𝓡 3) ((𝓡 4).prod (𝓘(ℝ, ℝ))) ∞ d x) (ht : (d x).2 < 1)
    (hi : Function.Injective (mfderiv (𝓡 3) ((𝓡 4).prod (𝓘(ℝ, ℝ))) d x)) :
    Function.Injective (fderiv ℝ (cap ∘ d) x) := by
  intro v w e
  have hn : ContDiffAt ℝ ∞ (fun y : E 5 => ‖y‖) (cap (d x)) := by
    apply contDiffAt_norm ℝ
    exact norm_pos_iff.mp (by rw [radius _ ht]; exact sub_pos.mpr ht)
  have hs : ContDiffAt ℝ ∞ direction (cap (d x)) :=
    (hn.inv (by rw [radius _ ht]; exact (sub_pos.mpr ht).ne')).smul contDiffAt_id
  have ht' : ∀ᶠ z in 𝓝 x, (d z).2 < 1 :=
    hd.snd.continuousAt.eventually (gt_mem_nhds ht)
  have ev : fderiv ℝ (fun z => (d z).1.val) x v =
      fderiv ℝ (fun z => (d z).1.val) x w :=
    differential (smooth hd) hs (ht'.mono fun z hz => recover (d z) hz) e
  have et : fderiv ℝ (fun z => (d z).2) x v = fderiv ℝ (fun z => (d z).2) x w :=
    differential (smooth hd) (contDiffAt_const (c := (1:ℝ)) |>.sub hn)
      (ht'.mono fun z hz => by simp only [Function.comp_apply,radius _ hz,sub_sub_cancel]) e
  have h₁ : Function.Injective (mfderiv (𝓡 4) (𝓡 5)
      (Subtype.val : Sphere 4 → E 5) (d x).1) := by
    convert! injective_mvfderiv_subtypeVal_sphere (n := 4) (d x).1
  have hd' := hd.mdifferentiableAt (by simp)
  apply hi
  apply Prod.ext
  · apply h₁
    let f : E 3 → E 5 := Subtype.val ∘ (Prod.fst ∘ d)
    have h : mfderiv (𝓡 3) (𝓡 5) f x v = mfderiv (𝓡 3) (𝓡 5) f x w := by
      rw [mfderiv_eq_fderiv]
      exact ev
    unfold f at h
    erw [mfderiv_comp x ((contMDiff_coe_sphere (m := ∞) (n := 4) (E := E 5) (d x).1).mdifferentiableAt (by simp))
        (mdifferentiableAt_fst.comp x hd'),
      mfderiv_comp x mdifferentiableAt_fst hd',mfderiv_fst] at h
    exact h
  · have h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Prod.snd ∘ d) x v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Prod.snd ∘ d) x w := by
      rw [mfderiv_eq_fderiv]
      exact et
    rw [mfderiv_comp x mdifferentiableAt_snd hd',mfderiv_snd] at h
    exact h

/-- Radially embed any product filling in the standard unit ball. -/
def balls {m : ℕ} {L : TwoLink m} (B : (Ambient.fromSphere L).Balls) : SliceDisks L where
  disk i := cap ∘ B.disk i
  smooth i x hx := smooth (B.smooth i x hx)
  immersion i x hx := immersion (B.smooth i x hx) (B.height i x hx).2 (B.immersion i x hx)
  inj i := injOn.comp (B.inj i) (fun x hx => (B.height i x hx).2)
  inside i x hx := by
    rw [Metric.mem_ball, dist_zero_right, Function.comp_apply,
      radius _ (B.height i x (Metric.ball_subset_closedBall hx)).2]
    exact sub_lt_self _ (B.interior i x hx)
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    exact Set.disjoint_left.mp (B.disjoint hij) ⟨x,hx,rfl⟩
      ⟨y,hy,injOn (B.height j y hy).2 (B.height i x hx).2 h⟩
  collar := by
    obtain ⟨a,ha,ha',h⟩ := B.collar
    refine ⟨a,ha,ha',fun i x r hr => ?_⟩
    rw [Function.comp_apply,h i x r hr,cap]
    simp only [sub_sub_cancel]
    rfl

end TwoLink.Radial
