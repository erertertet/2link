module

public import TwoLink.External.MeridianBall
public import TwoLink.External.MeridianHomology
public import TwoLink.External.RelativeBall

/-!
# The extension for the prime quotient and its open disc charts

First combine integral acyclicity above degree one, the meridian basis,
the attachment calculation and the sphere extension theorem. Then pull
the disjoint target charts back to the source and record the properness
needed for relative smoothing on a closed ball.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Topology SurgerySpace MeridianAttach RelativeSmooth

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}
  {D : Classifier T x} {F : D.Boundary}

theorem Classifier.vanish (D : Classifier T x) (hm : 2 ≤ m) (n : ℕ) :
    Subsingleton (Ambient.H (n+2) (Y D.a)) := by
  have := Milnor.prime_vanishing hm L x n
  exact MeridianAttach.vanish D.a (D.c x) D.ν D.loops D.basis n

theorem extension (T : ProductTube L) (x : L.Complement) (hm : 2 ≤ m) :
    ∃ (D : Classifier T x) (F : D.Boundary), Nonempty F.Extension := by
  obtain ⟨D⟩ := classifier T x hm
  obtain ⟨F⟩ := D.boundary
  have := D.vanish hm 0
  have := D.vanish hm 1
  have := D.vanish hm 2
  exact ⟨D,F,F.extend⟩

namespace Classifier.Boundary.Extension

variable (G : F.Extension)

def domain (i : Fin m) : Set (E 5) := G.f ⁻¹' range (inside D.a i)

lemma open_domain (i : Fin m) : IsOpen (G.domain i) :=
  (inside_open D.a i).isOpen_range.preimage G.f.continuous

def coord (i : Fin m) (z : E 5) : E 2 :=
  (((inside_open D.a i).toOpenPartialHomeomorph _).symm (G.f z)).val

lemma coord_small (i : Fin m) (z : E 5) : ‖G.coord i z‖ < 1 := by
  exact mem_ball_zero_iff.mp (((inside_open D.a i).toOpenPartialHomeomorph _).symm (G.f z)).property

lemma coord_cont (i : Fin m) : ContinuousOn (G.coord i) (G.domain i) := by
  intro z hz
  have h : G.f z ∈ ((inside_open D.a i).toOpenPartialHomeomorph _).target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact hz
  exact (continuous_subtypeVal.continuousAt.comp
    ((((inside_open D.a i).toOpenPartialHomeomorph _).symm.continuousAt h).comp
      G.f.continuous.continuousAt)).continuousWithinAt

lemma disk_coord {i : Fin m} {z : E 5} (hz : z ∈ G.domain i) :
    disk D.a i (G.coord i z) = G.f z :=
  (inside_open D.a i).toOpenPartialHomeomorph_right_inv _ hz

lemma coord_iff (i : Fin m) (z : E 5) {v : E 2} (hv : ‖v‖ < 1) :
    G.f z = disk D.a i v ↔ z ∈ G.domain i ∧ G.coord i z = v := by
  constructor
  · intro h
    have hz : z ∈ G.domain i := ⟨⟨v,mem_ball_zero_iff.mpr hv⟩,h.symm⟩
    exact ⟨hz,(disk_unique D.a hv (h.symm.trans (G.disk_coord hz).symm)).2.symm⟩
  rintro ⟨hz,rfl⟩
  exact (G.disk_coord hz).symm

lemma domain_unique {i j : Fin m} {z : E 5} (h : z ∈ G.domain i) (k : z ∈ G.domain j) :
    i = j :=
  (disk_unique D.a (G.coord_small i z) ((G.disk_coord h).trans (G.disk_coord k).symm)).1

theorem compact_band (i : Fin m) {r : ℝ} (hr : r < 1) :
    IsCompact (band (G.domain i) (G.coord i) r) := by
  have he : band (G.domain i) (G.coord i) r =
      closedBall 0 1 ∩ G.f ⁻¹' (disk D.a i '' closedBall 0 r) := by
    ext z
    constructor
    · rintro ⟨hz,hb,hv⟩
      exact ⟨mem_closedBall_zero_iff.mpr hb,_,mem_closedBall_zero_iff.mpr hv,G.disk_coord hz⟩
    rintro ⟨hb,v,hv,he⟩
    have hw := mem_closedBall_zero_iff.mp hv
    obtain ⟨hz,rfl⟩ := (G.coord_iff i z (hw.trans_lt hr)).mp he.symm
    exact ⟨hz,mem_closedBall_zero_iff.mp hb,hw⟩
  rw [he]
  exact (isCompact_closedBall _ _).inter_right ((disk_closed D.a i hr).preimage G.f.continuous)

lemma collar_iff (i : Fin m) {z : E 5} (hz : 1/2 ≤ ‖z‖) {v : E 2} (hv : ‖v‖ < 1) :
    z ∈ G.domain i ∧ G.coord i z = v ↔ ∃ p, unit z = T.tubeMap i (p,v) := by
  rw [← G.coord_iff i z hv,G.outer _ hz,F.disc_iff _ _ hv]

lemma coords_on_ray (i : Fin m) (p : Sphere 2) {v : E 2} (hv : ‖v‖ < 1)
    {r : ℝ} (hr : 1/2 ≤ r) : r • (T.tubeMap i (p,v)).val ∈ G.domain i ∧
      G.coord i (r • (T.tubeMap i (p,v)).val) = v :=
  (G.coord_iff i _ hv).mp (G.on_tube i p (hv.trans (by norm_num)) hr)

end Classifier.Boundary.Extension
end TwoLink.External.Meridian
