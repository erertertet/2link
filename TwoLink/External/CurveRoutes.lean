module

public import TwoLink.External.CurvePerturb
public import TwoLink.External.CurveRates

/-!
# The two arcs replacing parts of the original circle

The new core passes through the seam and then follows the ribbon.
The twisted curve returns through the ribbon and keeps the complementary
interval of the old circle fixed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold Real
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {T U Z : Tube X} {b : Sphere 1} {W : Window} {L w e : ℝ} {R : ℝ × ℝ → X} {γ : ℝ → X}

def round (U : Tube X) (b : Sphere 1) (r : ℝ) := U.core (rotate r b)

def crossing (U : Tube X) (b : Sphere 1) (W : Window) (z : ℝ × ℝ) :=
  U.map (rotate (W.center z.2) b,z.1*z.2)

def returnArc (W : Window) (L : ℝ) (R : ℝ × ℝ → X) (z : ℝ × ℝ) :=
  R (W.time L z.2,z.1 * (z.2 - W.m))

lemma crossing_smooth (hU : U.Smooth) (b : Sphere 1) (W : Window) :
    ContMDiff plane (𝓡 2) ∞ (U.crossing b W) :=
  hU.contMDiff.comp
    ((rotate_smooth (W.center_smooth.comp contDiff_snd).contMDiff contMDiff_const).prodMk
      (contDiff_fst.mul contDiff_snd).contMDiff)

omit [ChartedSpace (E 2) X] in
lemma crossing_zero (U : Tube X) (b : Sphere 1) (W : Window) :
    leaf (U.crossing b W) 0 = U.round b ∘ W.center := by
  ext t
  simp [leaf,round,core,crossing]

lemma Collar.return_smooth (h : U.Collar b W L w R) {r : ℝ} :
    ∀ᶠ z in 𝓝 ((0:ℝ),r), ContMDiffAt plane (𝓡 2) ∞ (returnArc W L R) z := by
  let F := fun z : ℝ × ℝ => (W.time L z.2,z.1 * (z.2 - W.m))
  have hf : ContDiff ℝ ∞ F := ((W.time_smooth L).comp contDiff_snd).prodMk
    (contDiff_fst.mul (contDiff_snd.sub contDiff_const))
  have hL : 0 < L := by linarith [h.short,h.pos]
  have hp : IsLocalDiffeomorphAt plane (𝓡 2) ∞ R (F (0,r)) :=
    h.chart _ (W.time_range hL r) _ (by simp [h.pos.le])
  filter_upwards [hf.continuous.continuousAt.eventually (local_near hp)] with z hz
  exact hz.contMDiffAt.comp z (hf.contMDiff z)

structure Layout (T U : Tube X) (b : Sphere 1) (W : Window) (L w : ℝ)
    (R : ℝ × ℝ → X) (γ : ℝ → X) : Prop where
  first : T.Smooth
  second : U.Smooth
  transverse : T.Transverse U
  bridge : U.Bridge U (rotate W.d b) b U.traceᶜ L γ
  collar : U.Collar b W L w R
  along : ∀ t ∈ Icc 0 L, R (t,0) = γ t
  left : U.round b 0 ∉ T.trace
  right : U.round b W.d ∉ T.trace
  mid : U.round b W.m ∉ T.trace

namespace Layout

variable (h : Layout T U b W L w R γ)
include h

lemma ready_small :
    ∀ᶠ e in 𝓝[>] (0:ℝ), U.Ready b W L w R e e := by
  have hp := h.collar.pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < w/2 by positivity))] with e he h₁ h₂
  exact ⟨h.collar,⟨he,h₁.le⟩,by linarith,he,by linarith⟩

lemma return_zero : leaf (returnArc W L R) 0 = γ ∘ W.time L := by
  funext t
  simp only [leaf,returnArc,zero_mul,comp_apply]
  exact h.along _ (W.time_range h.bridge.pos t)

lemma central_simple : T.Simple (Icc (-1) 1) (leaf (U.crossing b W) 0) := by
  rw [crossing_zero]
  intro t ht
  have hp : U.core (rotate (W.center t) b) ∈ T.trace := ht.2
  have hm : t ≠ 0 := fun e => h.mid (by simpa [round,e] using hp)
  have h₁ : -1 < t := ht.1.1.lt_of_ne (fun e => h.left (by simpa [round,← e] using hp))
  have h₂ : t < 1 := ht.1.2.lt_of_ne (fun e => h.right (by simpa [round,e] using hp))
  exact (transverse_param h.first h.second (W.center_smooth.differentiable (by simp) t) hp).mpr
    ⟨h.transverse _ ⟨hp,U.core_mem _⟩,(W.center_speed ⟨h₁,h₂⟩ hm).ne'⟩

lemma return_simple (hd : T.Simple (Icc 0 L) γ) :
    T.Simple (Icc 0 W.d) (leaf (returnArc W L R) 0) := by
  rw [h.return_zero]
  intro r hr
  have hp : γ (W.time L r) ∈ T.trace := hr.2
  have h₁ : 0 < r := hr.1.1.lt_of_ne (fun e => h.left (by
    rw [← e,W.time_zero,h.bridge.stop] at hp
    simpa [round] using hp))
  have h₂ : r < W.d := hr.1.2.lt_of_ne (fun e => h.right (by
    rw [e,W.time_end,h.bridge.start] at hp;exact hp))
  have hs := (h.first.scalar (T.trace_subset hp)).comp (W.time L r) (h.bridge.regular _).1
  change deriv ((T.scalar ∘ γ) ∘ W.time L) r ≠ 0
  rw [deriv_comp r ((contMDiffAt_iff_contDiffAt.mp hs).differentiableAt (by simp))
    ((W.time_smooth L).differentiable (by simp) r)]
  exact mul_ne_zero (hd _ ⟨W.time_range h.bridge.pos r,hp⟩)
    (W.time_speed h.bridge.pos ⟨h₁,h₂⟩).ne

end Layout
end TwoLink.External.Curve.Tube
