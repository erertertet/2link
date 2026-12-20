module

public import TwoLink.External.ConnectPath
public import TwoLink.External.ConnectMark
public import TwoLink.External.ConnectExterior

/-!
# Marked routes inside the ball

Surjectivity on the boundary and path connectivity in the exterior
give paths whose images contract with fixed ends. Radial clipping
keeps the whole marked route inside a prescribed smaller ball.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open scoped Topology
open Set Function Filter Metric SurgerySpace MeridianAttach

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {r : ℝ}

theorem exterior_iff (M : Trace L) (z : E 5) :
    z ∈ (⋃ i, (M.P i).locus)ᶜ ↔ M.f z ∉ range (center M.a) := by
  refine ⟨fun hz => M.off ⟨z,hz⟩,?_⟩
  intro ho h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ho ⟨i,((M.fibre i z).mp hi).symm⟩

namespace Marked

variable (h : M.Marked)
include h

theorem onto_exterior :
    Surjective (FundamentalGroup.map M.mapOff (M.inclusion M.x)) := by
  intro u
  obtain ⟨v,hv⟩ := h.onto u
  rw [Connect.map_comp] at hv
  exact ⟨_,hv⟩

lemma clip_f (hr : 3/4 < r) (z : E 5) : M.f (clip r z) = M.f z := by
  have hp : 0 < r := by linarith
  rcases le_total ‖z‖ r with hz | hz
  · rw [clip_le hp hz]
  have hn := norm_pos_iff.mp (hp.trans_le hz)
  rw [clip_ge hp hz,h.radial _ _ hr,← h.radial (unit z) _ (hr.trans_le hz),
    unit_val hn,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

def trimOff (hr : 3/4 < r) : C(M.Exterior,M.Exterior) := by
  have hm (x : M.Exterior) : clip r x.val ∈ (⋃ i, (M.P i).locus)ᶜ := by
    rw [M.exterior_iff,h.clip_f hr]
    exact M.off x
  have hn (x : M.Exterior) : max r ‖x.val‖ ≠ 0 := ne_of_gt (lt_max_of_lt_left (by linarith))
  exact ⟨_,((continuous_const.div (continuous_const.max continuous_subtypeVal.norm) hn).smul
    continuous_subtypeVal).subtype_mk hm⟩

theorem route (hr : 3/4 < r) {x y : M.Exterior} (hx : ‖x.val‖ ≤ r) (hy : ‖y.val‖ ≤ r)
    {w : Off M.a} (h₁ : M.mapOff x = w) (h₂ : M.mapOff y = w) :
    ∃ p : Path x y, (∀ t, ‖(p t).val‖ ≤ r) ∧ Connect.Null M.mapOff p w := by
  obtain ⟨u⟩ := M.exterior_connected.joined x (M.inclusion M.x)
  obtain ⟨v⟩ := M.exterior_connected.joined (M.inclusion M.x) y
  obtain ⟨s,hs⟩ := Connect.realize_null h.onto_exterior u v h₁ h₂
  have hp : 0 < r := by linarith
  let q := h.trimOff hr
  have he (x : M.Exterior) (hx : ‖x.val‖ ≤ r) : x = q x :=
    Subtype.ext (clip_le hp hx).symm
  refine ⟨(s.map q.continuous).cast (he x hx) (he y hy),fun t => ?_,hs.congr fun t => ?_⟩
  · change ‖clip r (s t).val‖ ≤ r
    rw [clip_norm hp]
    exact min_le_left _ _
  exact Subtype.ext (h.clip_f hr _)

end Marked
end TwoLink.External.Meridian.Trace
