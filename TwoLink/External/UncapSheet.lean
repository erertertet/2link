module

public import TwoLink.External.UncapCone
public import TwoLink.External.UncapKeep

/-!
# Extending the filling along the cap

A point of radius r in the extended source maps to reciprocal radius
in the cap. The two definitions agree on an annulus by the exact
incoming collar condition. Distinct sheets and distinct points stay
separate across the seam.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Uncap

open Set Topology Metric Function Filter Manifold Ambient CapEnds
open scoped ContDiff Manifold

variable {V : Cobordism (Sphere 4)} (C : Capped V)
  {m : ℕ} {L : TwoLink m} (F : V.Filling (fromSphere L))

def sheet (i : Fin m) (x : E 3) : C.W :=
  if ‖x‖ < 1 then retain C (F.disk i x) else C.cap (ray L i x)

lemma small_mem {x : E 3} (h : ‖x‖ < 1) : x ∈ ball (0:E 3) 1 := by
  rwa [mem_ball,dist_zero_right]

lemma large_ne {x : E 3} (h : ¬ ‖x‖ < 1) : x ≠ 0 := by
  rintro rfl
  exact h (by simp)

lemma ray_bound (L : TwoLink m) (i : Fin m) {x : E 3} (h : ¬ ‖x‖ < 1) :
    ‖ray L i x‖ ≤ 1 := by
  rw [ray_norm L i (large_ne h)]
  exact inv_le_one_of_one_le₀ (le_of_not_gt h)

lemma sheet_large (i : Fin m) {x : E 3} (hx : 1 ≤ ‖x‖) :
    sheet C F i x = C.cap (ray L i x) := by rw [sheet,ite_eq_right hx.not_gt]

lemma sheet_near (i : Fin m) {x : E 3} (hx : ¬ ‖x‖ < 1) :
    sheet C F i =ᶠ[𝓝 x] C.cap ∘ ray L i := by
  obtain ⟨a,ha,hb,h⟩ := F.collar
  have hlt := hb.trans_le (le_of_not_gt hx)
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
  rw [comp_apply,sheet]
  split
  next hm =>
    have hp : 0 < ‖y‖ := ha.trans hy
    have he := h i (FrameTube.angle y) ‖y‖ ⟨hy.le,hm.le⟩
    have hout : ‖y‖ • (FrameTube.angle y).val = y := out_polar (norm_pos_iff.mp hp)
    rw [hout] at he
    rw [he,retain_join _ _ _ hp]
    rfl
  next => rfl

lemma sheet_regular (i : Fin m) (x : E 3) :
    ContMDiffAt (𝓡 3) (𝓡 5) ∞ (sheet C F i) x ∧
      IsDiffImmersionAt (𝓡 3) (𝓡 5) (sheet C F i) x := by
  by_cases hx : ‖x‖ < 1
  · have h : sheet C F i =ᶠ[𝓝 x] retain C ∘ F.disk i := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [sheet,ite_eq_left hy,comp_apply]
    have hm := ball_subset_closedBall (small_mem hx)
    obtain ⟨hs,hi⟩ := retain_regular C (F.into i hm)
    exact ⟨(hs.comp x (F.smooth i x hm)).congr_of_eventuallyEq h,
      (hi.comp (IsDiffImmersionAt.of_injective_of_finiteDimensional
        (F.immersion i x hm))).congr h⟩
  · have h := sheet_near C F i hx
    have he := C.capLocal (ray L i x)
    exact ⟨(he.contMDiffAt.comp x (ray_smooth L i (large_ne hx)).contMDiffAt).congr_of_eventuallyEq h,
      ((he.isDiffImmersionAt (by simp)).comp (ray_regular L i (large_ne hx))).congr h⟩

lemma sheet_avoid (p : Sphere 4) (i : Fin m) (x : E 3) : sheet C F i x ≠ pole C p := by
  rw [sheet]
  split
  next h => exact pole_off_fill C F p i (ball_subset_closedBall (small_mem h))
  next h => exact pole_off_cap C p (ray_bound L i h)

lemma sheet_cap (i : Fin m) {x : E 3} {z : E 5} (hz : ‖z‖ ≤ 1)
    (he : sheet C F i x = C.cap z) : 1 ≤ ‖x‖ ∧ ‖z‖ = ‖x‖⁻¹ := by
  rw [sheet] at he
  split at he
  next h => exact (hz.not_gt (retain_strict C (F.interior i (small_mem h)) he)).elim
  next h =>
    rw [← C.capOpen.injective he,ray_norm L i (large_ne h)]
    exact ⟨le_of_not_gt h,rfl⟩

lemma sheet_injective {i j : Fin m} {x y : E 3}
    (he : sheet C F i x = sheet C F j y) : i = j ∧ x = y := by
  by_cases hx : ‖x‖ < 1
  · by_cases hy : ‖y‖ < 1
    · have h := ball_subset_closedBall (small_mem hx)
      have k := ball_subset_closedBall (small_mem hy)
      rw [sheet,sheet,ite_eq_left hx,ite_eq_left hy] at he
      have e := retain_inj C (F.into i h) (F.into j k) he
      have hij : i = j := by
        by_contra hn
        exact disjoint_left.mp (F.disjoint hn) ⟨x,h,e⟩ ⟨y,k,rfl⟩
      subst j
      exact ⟨rfl,F.inj i h k e⟩
    · rw [sheet_large C F j (le_of_not_gt hy)] at he
      exact ((sheet_cap C F i (ray_bound L j hy) he).1.not_gt hx).elim
  · rw [sheet_large C F i (le_of_not_gt hx)] at he
    have hy := (sheet_cap C F j (ray_bound L i hx) he.symm).1
    rw [sheet_large C F j hy] at he
    exact ray_injective L (large_ne hx) (large_ne hy.not_gt) (C.capOpen.injective he)

end TwoLink.External.Uncap
