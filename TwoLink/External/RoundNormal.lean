module

public import TwoLink.External.RoundScale
public import TwoLink.External.RoundEdit

/-!
# The two critical points of the level framing

The lower one has index two. The upper one has index one. In both
cases the disk factor is exactly the original inserted disk rescaled
by the same positive constant.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height.Horizontal

open Set Function Filter Topology Manifold Metric Morse SurgerySpace Round
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {c : ℝ} {Y : Level 2 H.f c}
  {P : EndShift 3 H.f c} (T : H.Horizontal Y P)

def top : T.site.result.X := T.site.t.insert (north,0)
def bottom : T.site.result.X := T.site.t.insert (south,0)

lemma top_height : T.roundEdit.f T.top = c + T.W.δ/2 :=
  (T.roundEdit.insert (z := (north,0)) (by simp)).trans T.upper_value

lemma bottom_height : T.roundEdit.f T.bottom = c - T.W.δ/2 :=
  (T.roundEdit.insert (z := (south,0)) (by simp)).trans T.lower_value

lemma gap : T.roundEdit.f T.bottom < T.roundEdit.f T.top := by
  rw [T.top_height,T.bottom_height];linarith [T.W.pos]

def upperChart : Patch 1 1 → ModelSpace 3 1 := coord T.W.δ north

def lowerChart (z : Patch 1 1) : ModelSpace 3 2 := (coord T.W.δ south z).swap

lemma upperChart_disk (w : E 2) : T.upperChart (north,w) = (0,coeff T.W.δ • w) :=
  coord_on _ north_u _

lemma lowerChart_disk (w : E 2) : T.lowerChart (south,w) = (coeff T.W.δ • w,0) := by
  rw [lowerChart,coord_on _ south_u]; rfl

lemma top_formula : ∀ᶠ z : Patch 1 1 in 𝓝 (north,0),
    T.roundEdit.g z = T.roundEdit.g (north,0) + ‖(T.upperChart z).2‖^2 -
      ‖(T.upperChart z).1‖^2 := by
  filter_upwards [continuousAt_fst.eventually (den_positive north_u),
    continuousAt_snd.eventually quadratic] with z h₁ h₂
  rw [T.upper_value]
  change T.g z = _ + ‖(coord _ north z).2‖^2 - ‖(coord _ north z).1‖^2
  rw [g,coord_deficit T.W.pos north_u h₁,coord_plane T.W.pos,north_v,h₂]
  ring

lemma bottom_formula : ∀ᶠ z : Patch 1 1 in 𝓝 (south,0),
    T.roundEdit.g z = T.roundEdit.g (south,0) + ‖(T.lowerChart z).2‖^2 -
      ‖(T.lowerChart z).1‖^2 := by
  filter_upwards [continuousAt_fst.eventually (den_positive south_u),
    continuousAt_snd.eventually quadratic] with z h₁ h₂
  rw [T.lower_value]
  change T.g z = _ + ‖(coord _ south z).1‖^2 - ‖(coord _ south z).2‖^2
  rw [g,coord_deficit T.W.pos south_u h₁,coord_plane T.W.pos,south_v,h₂]
  ring

theorem upper_normal :
    ∃ N : Normal 3 T.roundEdit.f T.top, N.index = 1 ∧
      ∀ᶠ z in 𝓝 (north,0), HEq (N.e (T.site.t.insert z)) (T.upperChart z) :=
  T.roundEdit.install (z := (north,0)) (by simp) (by decide : 1 ≤ 3)
    (d := T.upperChart) (coord_local T.W.pos north_u) (coord_zero _ north_u) T.top_formula

theorem lower_normal :
    ∃ N : Normal 3 T.roundEdit.f T.bottom, N.index = 2 ∧
      ∀ᶠ z in 𝓝 (south,0), HEq (N.e (T.site.t.insert z)) (T.lowerChart z) := by
  refine T.roundEdit.install (z := (south,0)) (by simp) (by decide : 2 ≤ 3)
    (d := T.lowerChart) ?_ ?_ T.bottom_formula
  · exact (coord_local T.W.pos south_u).comp _ _
      ((ContinuousLinearEquiv.prodComm ℝ (E 1) (E 2)).toDiffeomorph.isLocalDiffeomorph _)
  rw [lowerChart,coord_zero _ south_u]
  rfl

theorem round_added : T.roundEdit.added = {(south,0),(north,0)} := by
  ext z
  constructor
  · exact T.candidates
  rintro (rfl|h)
  · obtain ⟨N,_,_⟩ := T.lower_normal
    exact ⟨by simp,(T.roundEdit.insert_critical (by simp)).mp
      (N.converse T.roundEdit.smooth_f).1⟩
  obtain rfl : z = (north,0) := h
  obtain ⟨N,_,_⟩ := T.upper_normal
  exact ⟨by simp,(T.roundEdit.insert_critical (by simp)).mp
    (N.converse T.roundEdit.smooth_f).1⟩

lemma round_valid : T.roundEdit.Valid := by
  constructor
  · rw [T.round_added]
    exact (finite_singleton _).insert _
  · intro z hz
    rcases T.candidates hz with rfl|rfl
    · exact ⟨T.lower_normal.choose⟩
    exact ⟨T.upper_normal.choose⟩
  · intro z hz w hw he
    rcases T.candidates hz with rfl|rfl <;> rcases T.candidates hw with rfl|rfl
    · rfl
    · rw [T.lower_value,T.upper_value] at he;linarith [T.W.pos]
    · rw [T.upper_value,T.lower_value] at he;linarith [T.W.pos]
    rfl
  intro x hx z hz he
  refine T.W.clear x ?_ hx.2
  rw [he]
  rcases T.candidates hz with rfl|rfl
  · rw [T.lower_value,abs_lt];constructor <;> linarith [T.W.pos]
  rw [T.upper_value,abs_lt];constructor <;> linarith [T.W.pos]

def roundHeight : T.site.result.Height := T.round_valid.height

theorem round_points : points 3 T.roundHeight.f T.site.result.K =
    T.site.t.transfer '' points 3 H.f B.K ∪ {T.bottom,T.top} := by
  change points 3 T.roundEdit.f _ = _
  rw [T.roundEdit.points_eq,T.round_added,image_insert_eq,image_singleton]
  rfl

end TwoLink.External.FibreBody.Height.Horizontal
