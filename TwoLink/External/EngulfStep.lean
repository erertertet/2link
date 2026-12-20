module

public import TwoLink.External.EngulfDiagram

/-!
# One compression on a manifold

The cell can be recentered at any point within one unit of its origin.
The inner ball still collapses, and the displacement estimates are uniform
in that recentering.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Cell

open Set Filter Topology Metric Function Polar
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  (e : Cell X)

lemma center_apply (p z : E 5) : (e.center p).map z = e.map (p+z) := by
  change e.map (p + (1:ℝ) • z) = _
  rw [one_smul]

def core : Set X := e.map '' ball (0:E 5) 1

lemma core_open : IsOpen e.core := e.regular.isOpenMap _ isOpen_ball

lemma core_mem : e.map 0 ∈ e.core := mem_image_of_mem _ (mem_ball_self one_pos)

def act (m : Mesh 2) (t : ℝ) : X → X := e.extend (m.f t)

lemma act_map (m : Mesh 2) (t : ℝ) (z : E 5) :
    e.act m t (e.map z) = e.map (m.f t z) := e.extend_map _ _

lemma act_core (m : Mesh 2) {p : E 5} (hp : ‖p‖ < 1) {x : X} (hx : x ∈ e.core)
    (hn : x ∉ (e.center p).map '' m.bad) :
    (e.center p).act m 0 x ∈ (e.center p).map '' m.good := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he : e.map z = (e.center p).map (z-p) := by rw [center_apply,add_sub_cancel]
  rw [he] at hn ⊢
  rw [act_map]
  apply mem_image_of_mem
  apply m.collapse _ (fun hu => hn (mem_image_of_mem _ hu))
  rw [mem_ball,dist_zero_right] at hz
  linarith [norm_sub_le z p]

lemma act_avoids (m : Mesh 2) (p : E 5) {B : Set X} {x : X}
    (hb : x ∉ B) (hn : x ∉ (e.center p).map '' m.bad)
    (hq : x ∉ pull e p m.relation B) : (e.center p).act m 0 x ∉ B := by
  by_cases h : x ∈ range (e.center p).map
  · obtain ⟨z,rfl⟩ := h
    rw [act_map]
    by_cases hz : ‖z‖ ≤ 2+2
    · intro hy
      apply hq
      exact ⟨z,m.f 0 z,m.graph_mem hz (fun hm => hn (mem_image_of_mem _ hm)),
        by rwa [← center_apply],e.center_apply _ _⟩
    rw [m.fixed _ (not_le.mp hz).le]
    exact hb
  rw [act,extend_out _ _ h]
  exact hb

variable [T2Space X]

lemma act_motion (m : Mesh 2) {t : ℝ} (ht : t ≠ 0) :
    ∃ D : X ≃ₘ⟮𝓡 5,𝓡 5⟯ X, (D : X → X) = e.act m t := by
  obtain ⟨D,hD⟩ := m.motion ht
  have hs : ∃ B : ℝ, ∀ z, B < ‖z‖ → D.map z = z :=
    ⟨2+2,fun z h => by rw [hD]; exact m.fixed _ h.le⟩
  exact ⟨e.transfer D hs,congrArg e.extend hD⟩

lemma act_smooth (m : Mesh 2) {x : X} (h : x ∉ e.map '' m.bad) :
    ContMDiffAt (𝓡 5) (𝓡 5) ∞ (e.act m 0) x := by
  apply e.extend_smooth ⟨2+2,fun z hz => m.fixed _ hz.le⟩
  intro z hz
  have hn : z ∉ m.bad := fun h' => h ⟨z,h',hz⟩
  have hs : ContDiffAt ℝ ∞ (m.f 0) z :=
    (m.joint (t := 0) (Or.inr hn)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  exact hs.contMDiffAt

lemma act_joint (m : Mesh 2) {x : X} (h : x ∉ e.map '' m.bad) :
    ContinuousAt (fun q : ℝ × X => e.act m q.1 q.2) (0,x) := by
  by_cases he : x ∈ range e.map
  · have hm : e.inv x ∉ m.bad := fun ht => h ⟨_,ht,e.right he⟩
    have hg : ContinuousAt (fun q : ℝ × X => (q.1,e.inv q.2)) (0,x) :=
      continuousAt_fst.prodMk ((e.inv_diff he).1.continuousAt.comp continuousAt_snd)
    have hs := e.continuous.continuousAt.comp
      ((m.joint (t := 0) (Or.inr hm)).continuousAt.comp
        (f := fun q : ℝ × X => (q.1,e.inv q.2)) (x := (0,x)) hg)
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (e.open_range.mem_nhds he)] with q hq
    exact e.extend_in _ hq
  · have hc := ((isCompact_closedBall (0:E 5) (2+2)).image e.continuous).isClosed
    have hm : x ∈ (e.map '' closedBall 0 (2+2))ᶜ := fun h' => he (image_subset_range _ _ h')
    apply continuousAt_snd.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (hc.isOpen_compl.mem_nhds hm)] with q hq
    by_cases hq' : q.2 ∈ range e.map
    · have hn : e.inv q.2 ∉ closedBall 0 (2+2) := fun ht => hq ⟨_,ht,e.right hq'⟩
      rw [mem_closedBall,dist_zero_right,not_le] at hn
      rw [act,extend_in _ _ hq',m.fixed _ hn.le,e.right hq']
    exact e.extend_out _ hq'

omit [T2Space X] in
lemma choose_mesh {K U : Set X} (hK : IsClosed K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ m : Mesh 2, ∀ p : E 5, ‖p‖ < 1 → MapsTo ((e.center p).act m 0) K U := by
  let S := closedBall (0:E 5) 5 ∩ e.map ⁻¹' K
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right (hK.preimage e.continuous)
  let V := (fun q : E 5 × E 5 => e.map (q.1 + q.2)) ⁻¹' U
  have hv : IsOpen V := hU.preimage (e.continuous.comp (continuous_fst.add continuous_snd))
  have hh : S ×ˢ ({0} : Set (E 5)) ⊆ V := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    change e.map (x+y) ∈ U
    rw [hy,add_zero]
    exact hs hx.2
  obtain ⟨W,Z,_,hz,hw,h₀,hm⟩ := generalized_tube_lemma hc isCompact_singleton hv hh
  obtain ⟨η,hη,hη'⟩ := Metric.isOpen_iff.mp hz _ (h₀ (mem_singleton _))
  obtain ⟨m,hm'⟩ := exists_mesh (show (0:ℝ) < 2 by norm_num) hη
  refine ⟨m,?_⟩
  intro p hp x hx
  by_cases he : x ∈ range (e.center p).map
  · obtain ⟨z,rfl⟩ := he
    rw [act_map]
    by_cases h : ‖z‖ ≤ 2+2
    · rw [center_apply] at hx ⊢
      have hc' : p+z ∈ S := ⟨by rw [mem_closedBall,dist_zero_right]; linarith [norm_add_le p z],hx⟩
      have hd : m.f 0 z - z ∈ Z := hη' (by
        rw [mem_ball,dist_zero_right,← dist_eq_norm]
        exact (m.close _ _).trans_lt hm')
      have hu : e.map ((p+z)+(m.f 0 z-z)) ∈ U :=
        hm (show (p+z,m.f 0 z-z) ∈ W ×ˢ Z from ⟨hw hc',hd⟩)
      rwa [add_assoc,add_sub_cancel] at hu
    rw [m.fixed _ (not_le.mp h).le]
    exact hs hx
  rw [act,extend_out _ _ he]
  exact hs hx

end TwoLink.External.Engulf.Cell
