module

public import TwoLink.External.EngulfSweepAccumulation

/-!
# Advancing the homotopy time on one patch

A smooth function of the spatial variable records the amount by which
time has advanced. On a single patch, two such functions give nearby
parametrizations when the time interval is small. At a degenerate time
interval the bridge consists of two identical regular strips.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Filter Topology Function Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {p : ℕ} {K : Set X} {f g : E p → X}
  {F : E p × ℝ → X} {a b : E p → ℝ} {t : ℝ}

def slice (F : E p × ℝ → X) (t : ℝ) (x : E p) := F (x,t)

def timed (F : E p × ℝ → X) (a : E p → ℝ) (z : ℝ × ℝ) (x : E p) :=
  F (x,z.1 + (z.2-z.1)*a x)

omit [TopologicalSpace X] [ChartedSpace (E 5) X] in
@[simp]
theorem timed_diag (F : E p × ℝ → X) (a : E p → ℝ) (t : ℝ) :
    timed F a (t,t) = slice F t := by
  funext x
  simp [timed,slice]

theorem timed_smooth (hs : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ F)
    (ha : ContDiff ℝ ∞ a) :
    ContMDiff 𝓘(ℝ,(ℝ × ℝ) × E p) (𝓡 5) ∞ (uncurry (timed F a)) := by
  let u (z : (ℝ × ℝ) × E p) := (z.2,z.1.1 + (z.1.2-z.1.1)*a z.2)
  have hu : ContDiff ℝ ∞ u := contDiff_snd.prodMk (contDiff_fst.fst.add
    ((contDiff_fst.snd.sub contDiff_fst.fst).mul (ha.comp contDiff_snd)))
  exact hs.comp hu.contMDiff

theorem slice_smooth (hs : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ F) (t : ℝ) :
    ContMDiff (𝓡 p) (𝓡 5) ∞ (slice F t) :=
  hs.comp ((contDiff_id.prodMk (contDiff_const (c := t))).contMDiff)

namespace MovePatch

variable (P : MovePatch X p)

lemma move_eq (hf : ∀ x ∈ P.B, f x ∈ range P.e.map)
    (hg : ∀ x ∈ P.B, g x ∈ range P.e.map)
    (he : ∀ x, f x ≠ g x → P.H.h x = 1) :
    P.move (fun x => P.e.inv (g x) - P.e.inv (f x)) f = g := by
  funext x
  by_cases h : x ∈ P.B
  · rw [P.move_in (hf x h)]
    simp only [offset,comp_apply]
    by_cases hm : f x = g x
    · rw [hm,sub_self,smul_zero,add_zero,P.e.right (hg _ h)]
    · rw [he x hm,one_smul,add_sub_cancel,P.e.right (hg _ h)]
  · have hz : x ∉ tsupport P.H.h := fun h' => h (interior_subset (P.supp h'))
    rw [P.move_out hz]
    by_contra hn
    exact hz (subset_tsupport _ (mem_support.mpr ((he x hn).trans_ne one_ne_zero)))

theorem timed_cell (hs : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ F)
    (ha : ContDiff ℝ ∞ a) (he : ∀ x ∈ P.B, slice F t x ∈ range P.e.map) :
    ∀ᶠ z in 𝓝 (t,t), ∀ x ∈ P.B, timed F a z x ∈ range P.e.map := by
  apply tube P.compact
  intro x hx
  exact (timed_smooth hs ha).continuous.continuousAt.eventually (P.e.open_range.eventually_mem
    (by rw [uncurry_apply_pair,timed_diag]; exact he x hx))

theorem timed_inv (hs : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ F)
    (ha : ContDiff ℝ ∞ a) (he : ∀ x ∈ P.B, slice F t x ∈ range P.e.map) :
    ∀ x ∈ P.B, ∀ᶠ z in 𝓝 ((t,t),x),
      ContDiffAt ℝ ∞ (P.e.inv ∘ uncurry (timed F a)) z := by
  intro x hx
  apply smooth_coord _ (Eventually.of_forall (timed_smooth hs ha))
  rw [uncurry_apply_pair,timed_diag]
  exact he x hx

variable [T2Space X]

theorem advance {y : E 5} (h₀ : AddPoint X) (h₁ : p = 2 → AddPlate 1 X)
    (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (hs : ContMDiff 𝓘(ℝ,E p × ℝ) (𝓡 5) ∞ F)
    (he : ∀ x ∈ P.B, slice F t x ∈ range P.e.map)
    (hr : Regular (affine (P.e.inv ∘ slice F t) (fun _ => y)) (wide P.B))
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (heq : ∀ x, a x ≠ b x → P.H.h x = 1) :
    ∀ᶠ z in 𝓝 (t,t), Acc K (timed F a z) → Acc K (timed F b z) := by
  let U := fun z => P.e.inv ∘ timed F a z
  let Q := fun z x => P.e.inv (timed F b z x) - P.e.inv (timed F a z x)
  have hQ (x) (hx : x ∈ P.B) : ∀ᶠ z in 𝓝 ((t,t),x), ContDiffAt ℝ ∞ (uncurry Q) z := by
    filter_upwards [P.timed_inv hs hb he x hx,P.timed_inv hs ha he x hx] with z h₁' h₂'
    exact h₁'.sub h₂'
  have hv : Bridge P.B P.H (U (t,t)) (Q (t,t)) y := by
    have hq : Q (t,t) = fun _ => 0 := by funext x; simp [Q]
    have hu : U (t,t) = P.e.inv ∘ slice F t := by simp [U]
    have ho : offset P.H (U (t,t)) (Q (t,t)) = U (t,t) := by funext x; simp [offset,hq]
    unfold Bridge
    rw [ho,hq,hu]
    simpa using hr
  have hv' := Bridge.stable (U := U) (Q := Q) (Y := fun _ => y) P.compact hv
    (P.timed_inv hs ha he) hQ contDiff_const
  have hQ' : ∀ᶠ z in 𝓝 (t,t), ∀ x ∈ P.B, ∀ᶠ w in 𝓝 (z,x),
      ContDiffAt ℝ ∞ (uncurry Q) w :=
    tube P.compact fun _ hx => eventually_eventually_nhds.mpr (hQ _ hx)
  filter_upwards [P.timed_cell hs ha he,P.timed_cell hs hb he,hv',hQ'] with z hu hw hr' hq h
  have ht : ContDiff ℝ ∞ (fun x : E p => (z,x)) := contDiff_const.prodMk contDiff_id
  have hq' (x) (hx : x ∈ P.B) : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ (Q z) u :=
    (ht.continuous.continuousAt.eventually (hq x hx)).mono fun u hh => hh.comp u ht.contDiffAt
  have hh := P.acc h₀ h₁ hp hk hu hq' hr' h
  have hm : P.move (Q z) (timed F a z) = timed F b z := by
    apply P.move_eq hu hw
    intro x hn
    apply heq
    intro he'
    exact hn (by simp only [timed,he'])
  rwa [hm] at hh

end MovePatch
end TwoLink.External.Engulf.Sweep
