module

public import TwoLink.External.MorseCancelDirection
public import TwoLink.External.MorseCancelSite

/-!
# Adapt a cutoff radius to a single incident foot

The incoming sphere contains the positive foot and misses the other.
On a sufficiently small transverse disk the spherical coordinate has a
strictly negative derivative along each outward ray away from the center.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace Cancellation
namespace Stage

variable (A : Stage f 0 3) (D : Stage f 1 2) (e : A.B.Space ≃ₘ^∞⟮𝓡 2,𝓡 2⟯ D.A.Space)
  (p : Sphere 0) {z : A.B.Space} {w : E 2} {δ : ℝ}

def anchor := A.angle (A.site D e p 0)

def cosine (z : A.B.Space) := axial (A.anchor D e p) (A.angle z).val

lemma cosine_smooth (h : z ∈ A.home) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (A.cosine D e p) z :=
  (axial_smooth _).contDiffAt.contMDiffAt.comp z
    ((sphere_val_smooth _ _).comp z (A.angle_smooth h))

lemma site_smooth_zero : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (A.site D e p) 0 :=
  A.site_smooth D e p (by rw [norm_zero]; exact limit_pos D.positive)

lemma site_cosine (h : A.site D e p 0 ∈ A.home) :
    ∀ᶠ w in 𝓝 0, w ≠ 0 → ∃ s < 0,
      HasDerivAt (fun t : ℝ => A.cosine D e p (A.site D e p ((1+t) • w))) s 0 := by
  let j : E 2 → E 3 := fun w => (A.angle (A.site D e p w)).val
  let r : E 3 → E 2 := fun v => A.disk D e (A.crossing.upper.sphereMap (unit v))
  have hs := A.site_smooth_zero D e p
  have hj : ContDiffAt ℝ ∞ j 0 :=
    ((sphere_val_smooth _ _).comp _ ((A.angle_smooth h).comp 0 hs)).contDiffAt
  have he : ∀ᶠ w in 𝓝 (0:E 2), A.crossing.upper.sphereMap (unit (j w)) = A.site D e p w := by
    filter_upwards [hs.continuousAt.eventually (A.home_open.eventually_mem h)] with w hw
    dsimp [j]
    rw [unit_val_eq]
    exact A.crossing.upper.sphere_right (A.home_iff.mp hw)
  have hd := A.disk_smooth D e (z := A.crossing.upper.sphereMap (unit (j 0)))
    (by rw [he.self_of_nhds]; exact A.site_source D e p _)
  have hr : ContDiffAt ℝ ∞ r (j 0) :=
    ((hd.comp (unit (j 0)) (A.crossing.upper.sphere_smooth _)).comp (j 0)
      (unit_smooth (sphere_ne (A.angle (A.site D e p 0))))).contDiffAt
  have hi : r ∘ j =ᶠ[𝓝 0] id := by
    filter_upwards [he,Metric.ball_mem_nhds _ (limit_pos D.positive)] with w hw hh
    change A.disk _ _ (A.crossing.upper.sphereMap (unit (j w))) = w
    rw [hw,A.disk_site D e p (mem_ball_zero_iff.mp hh)]
  exact tangent_decrease hj (hr.differentiableAt (by simp)) hi
    (fun _ => norm_eq_of_mem_sphere _) (A.anchor D e p) rfl

structure Caps (δ : ℝ) : Prop where
  pos : 0 < δ
  small : 8*δ ≤ D.d
  plus : ∀ w : E 2, ‖w‖^2 ≤ 2*δ → A.site D e p w ∈ A.home
  minus : ∀ w : E 2, ‖w‖^2 ≤ 2*δ → A.site D e (opposite p) w ∉ A.home
  facing : ∀ w : E 2, ‖w‖^2 ≤ 2*δ → 0 < A.cosine D e p (A.site D e p w)
  decrease : ∀ w : E 2, ‖w‖^2 ≤ 2*δ → w ≠ 0 → ∃ s < 0,
    HasDerivAt (fun t : ℝ => A.cosine D e p (A.site D e p ((1+t) • w))) s 0

theorem caps [T2Space X] (h : A.site D e p 0 ∈ A.home)
    (h' : A.site D e (opposite p) 0 ∉ A.home) :
    ∃ δ, A.Caps D e p δ := by
  have hp := (A.site_smooth_zero D e p).continuousAt.eventually (A.home_open.eventually_mem h)
  have hm := (A.site_smooth_zero D e (opposite p)).continuousAt.eventually
    (A.home_closed.isOpen_compl.eventually_mem h')
  have hc := ((A.cosine_smooth D e p h).comp 0 (A.site_smooth_zero D e p)).continuousAt
  have h0 : 0 < A.cosine D e p (A.site D e p 0) := by
    rw [cosine,anchor,axial_self]
    exact one_pos
  have hf := hc.eventually (lt_mem_nhds h0)
  have ha := hp.and (hm.and (hf.and (A.site_cosine D e p h)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ha
  let δ := min (D.d/8) (r^2/4)
  have hd := D.positive
  have hs (w : E 2) (hw : ‖w‖^2 ≤ 2*δ) : w ∈ Metric.ball (0:E 2) r := by
    rw [mem_ball_zero_iff]
    nlinarith [show δ ≤ r^2/4 from min_le_right _ _]
  exact ⟨δ,by unfold δ; positivity,by linarith [show δ ≤ D.d/8 from min_le_left _ _],
    fun w hw => (hb (hs w hw)).1,fun w hw => (hb (hs w hw)).2.1,
    fun w hw => (hb (hs w hw)).2.2.1,fun w hw => (hb (hs w hw)).2.2.2⟩

theorem caps_of_once [T2Space X] {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
    (P : Passage A.B D.A L R) (h : A.Once D P) : ∃ p δ, A.Caps D P.e p δ := by
  obtain ⟨q,hq,hu⟩ := h
  exact ⟨q,A.caps D P.e q (by rw [A.site_zero]; exact hq)
    (by rw [A.site_zero]; exact fun hh => opposite_ne q (hu _ hh))⟩

end Stage
end TwoLink.External.Morse
