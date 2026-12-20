module

public import TwoLink.External.MeridianPerturb
public import TwoLink.External.RegularFrame

/-!
# The smooth levels of the meridian map

Join the regular neighborhood inside the ball to the open outer collar.
The resulting complete level in Euclidean space is smooth, its portion
in the closed ball is compact, and its collar has the prescribed
parameterization at every radius greater than three quarters.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Filter Topology SurgerySpace MeridianAttach RelativeSmooth
open scoped ContDiff

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}
  {D : Classifier T x} {F : D.Boundary} {G : F.Extension}

namespace Classifier.Boundary.Extension.Adjustment

variable (J : G.Adjustment)

theorem neighborhood (h : Smooth T) (i : Fin m) :
    ∃ U : Set (E 5), IsOpen U ∧ U ⊆ G.domain i ∧
      (∀ z ∈ G.domain i, J.g i z = 0 ∨ 3/4 < ‖z‖ → z ∈ U) ∧
      ContDiffOn ℝ ∞ (J.g i) U ∧ ∀ z ∈ U, Function.Surjective (fderiv ℝ (J.g i) z) := by
  obtain ⟨O,ho,hl,hu,hs,hr⟩ := (J.regular i).submersion
  let V := G.domain i ∩ {z | 3/4 < ‖z‖}
  have hv : IsOpen V := (G.open_domain i).inter (isOpen_lt continuous_const continuous_norm)
  have he {z : E 5} (hz : z ∈ V) : J.g i =ᶠ[𝓝 z] G.coord i := by
    filter_upwards [hv.mem_nhds hz] with w hw using
      (J.regular i).unchanged w (.inl (le_of_lt hw.2))
  refine ⟨O ∪ V,ho.union hv,union_subset hu inter_subset_left,?_,?_,?_⟩
  · intro z hz hn
    by_cases hd : 3/4 < ‖z‖
    · exact Or.inr ⟨hz,hd⟩
    exact Or.inl (hl ⟨hz,by linarith,hn.resolve_right hd⟩)
  · intro z hz
    rcases hz with hz|hz
    · exact (hs.contDiffAt (ho.mem_nhds hz)).contDiffWithinAt
    have hd : 3/4 < ‖z‖ := hz.2
    exact ((G.collar_smooth h i hz.1 (by linarith)).congr_of_eventuallyEq (he hz)).contDiffWithinAt
  intro z hz
  rcases hz with hz|hz
  · exact hr z hz
  have hd : 3/4 < ‖z‖ := hz.2
  rw [(he hz).fderiv_eq]
  exact G.collar_submersion h i hz.1 (by linarith)

abbrev Level := RegularLevel (E 5) (E 2) (E 3)

theorem regular_level (h : Smooth T) (i : Fin m) :
    ∃ R : Level, R.g = J.g i ∧ R.U ⊆ G.domain i ∧
      (∀ z, z ∈ R.locus ↔ J.f z = center D.a i) ∧
      (∀ z ∈ G.domain i, 3/4 < ‖z‖ → z ∈ R.U) ∧ IsCompact (R.locus ∩ closedBall 0 1) := by
  obtain ⟨U,hu,hsub,hk,hs,hr⟩ := J.neighborhood h i
  let R : Level := ⟨by simp [E],U,J.g i,hu,hs,fun z hz _ => hr z hz⟩
  have he (z : E 5) : z ∈ R.locus ↔ J.f z = center D.a i := by
    rw [J.centre_iff]
    exact ⟨fun h => ⟨hsub h.1,h.2⟩,fun h => ⟨hk z h.1 (.inl h.2),h.2⟩⟩
  refine ⟨R,rfl,hsub,he,fun z hz hd => hk z hz (.inr hd),?_⟩
  have eq : R.locus ∩ closedBall 0 1 = level (G.domain i) (J.g i) := by
    ext z
    rw [mem_inter_iff,he,J.centre_iff,mem_closedBall_zero_iff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩
  rw [eq]
  exact (J.regular i).compact_level

end Classifier.Boundary.Extension.Adjustment
end TwoLink.External.Meridian
