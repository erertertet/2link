module

public import TwoLink.External.ConnectChart

/-!
# A uniform open tube for the joining arc

The full tube is a five-dimensional chart. Its two ends have the
exact original disk projection. The middle misses all the levels,
and the whole tube lies strictly inside the ball of radius nine tenths.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends.Arc

open scoped Topology ContDiff
open Function Set Metric Filter MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m} {A : M.Ends i}
    {B : A.Arc}

def window (r : ℝ) := Ioo (-5/4 : ℝ) (5/4) ×ˢ ball (0 : Cross) r

def Controlled (A : M.Ends i) (z : Box) (w : E 5) : Prop :=
  ‖w‖ < 9/10 ∧ ‖A.model z‖ < 1 ∧
  (z.1 ∈ middle → w ∈ (⋃ j, (M.P j).locus)ᶜ) ∧
  (5/6 ≤ |z.1| → w ∈ (M.P i).U ∧ (M.P i).g w = A.model z)

namespace Chart

variable (C : B.Chart)

lemma center (t : ℝ) (ht : t ∈ interval) : C.map (t,0) = B.g t := (C.good t ht).2.1

lemma near_control (t : ℝ) (ht : t ∈ band) :
    ∀ᶠ z in 𝓝 ((t,0) : Box), Controlled A z (C.map z) := by
  have hs := band_sub ht
  have hc := (C.good t hs).1.continuousAt
  have hn : ‖C.map (t,0)‖ < 9/10 := by rw [C.center t hs];exact B.size _ hs
  have hm : ∀ᶠ z in 𝓝 ((t,0) : Box), z.1 ∈ middle → C.map z ∈ (⋃ j, (M.P j).locus)ᶜ := by
    by_cases h : t ∈ middle
    · have hh : C.map (t,0) ∈ (⋃ j, (M.P j).locus)ᶜ := by rw [C.center t hs];exact B.off h
      exact (hc.eventually (M.open_exterior.eventually_mem hh)).mono fun _ he _ => he
    have ho : IsOpen middleᶜ := isClosed_Icc.isOpen_compl
    filter_upwards [continuousAt_fst.eventually (ho.eventually_mem h)] with z hz
    exact fun h => (hz h).elim
  filter_upwards [hc.norm.eventually (gt_mem_nhds hn),hm,A.cap_domain natural A.allowed_x hs,
    A.cap_domain C.σ A.allowed_y hs] with z hz hu hx hy
  have he : ‖A.model z‖ < 1 := by
    rw [← (end_proj hx).2]
    exact M.small _ _ (end_proj hx).1
  refine ⟨hz,he,hu,fun h => ?_⟩
  rcases le_abs.mp h with h | h
  · rw [C.right _ (by linarith)]
    exact end_proj hy
  rw [C.left _ (by linarith)]
  exact end_proj hx

theorem inverse :
    ∃ e : OpenPartialHomeomorph Box (E 5), (e : Box → E 5) = C.map ∧
      band ×ˢ ({0} : Set Cross) ⊆ e.source ∧
      ContDiffOn ℝ ∞ C.map e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  refine RegularLevel.inverse_near_compact (isCompact_Icc.prod isCompact_singleton) ?_ ?_ ?_
  · rintro ⟨s,u⟩ ⟨hs,hu⟩ ⟨t,v⟩ ⟨ht,hv⟩ he
    obtain rfl : u = 0 := hu
    obtain rfl : v = 0 := hv
    rw [C.center _ (band_sub hs),C.center _ (band_sub ht)] at he
    exact Prod.ext (B.inj (band_sub hs) (band_sub ht) he) rfl
  · rintro ⟨s,u⟩ ⟨hs,hu⟩
    obtain rfl : u = 0 := hu
    exact C.near _ hs
  rintro ⟨s,u⟩ ⟨hs,hu⟩
  obtain rfl : u = 0 := hu
  exact box_invertible (C.good _ (band_sub hs)).2.2

end Chart

structure Tube (B : A.Arc) where
  e : OpenPartialHomeomorph Box (E 5)
  r : ℝ
  pos : 0 < r
  source : e.source = window r
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  center : ∀ t ∈ band, e (t,0) = B.g t
  control : ∀ z ∈ e.source, Controlled A z (e z)

theorem tube (B : A.Arc) : Nonempty B.Tube := by
  obtain ⟨C⟩ := B.chart
  obtain ⟨e,he,hE,hf,hg⟩ := C.inverse
  let D := {z | Controlled A z (C.map z)}
  have hd : band ×ˢ ({0} : Set Cross) ⊆ e.source ∩ interior D := by
    refine subset_inter hE ?_
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    obtain rfl : v = 0 := hv
    exact mem_interior_iff_mem_nhds.mpr (C.near_control t ht)
  obtain ⟨U,V,_,ho,hu,hv,hs⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (e.open_source.inter isOpen_interior) hd
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hv (mem_singleton _)))
  have hsub : window r ⊆ e.source ∩ D := fun z hz =>
    let h := hs (show z ∈ U ×ˢ V from ⟨hu (Ioo_subset_Icc_self hz.1),hb hz.2⟩)
    ⟨h.1,interior_subset h.2⟩
  let d := e.restrOpen (window r) (isOpen_Ioo.prod isOpen_ball)
  have hj : d.source = window r := by
    change e.source ∩ window r = window r
    exact inter_eq_self_of_subset_right (hsub.trans inter_subset_left)
  have hd' : (d : Box → E 5) = C.map := he
  refine ⟨⟨d,r,hr,hj,?_,?_,?_,?_⟩⟩
  · rw [hd',hj]
    exact hf.mono (hsub.trans inter_subset_left)
  · exact hg.mono fun _ hz => hz.1
  · intro t ht
    rw [hd',C.center _ (band_sub ht)]
  intro z hz
  rw [hj] at hz
  rw [hd']
  exact (hsub hz).2

end TwoLink.External.Meridian.Trace.Ends.Arc
