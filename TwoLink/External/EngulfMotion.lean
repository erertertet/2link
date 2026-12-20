module

public import TwoLink.External.EngulfCell

/-!
# Compactly supported local diffeomorphisms are global diffeomorphisms

The values with exactly one preimage form a clopen set. Compact support
makes the map closed and supplies such a value near infinity.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Polar.Motion

open Set Filter Topology Function Metric
open scoped ContDiff

lemma bijective_of_closed_open {X : Type} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] {f : X → X} (hc : IsClosedMap f) (ho : IsOpenMap f)
    (hi : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    (he : ∃ y, ∃! x, f x = y) : Bijective f := by
  have hs : Surjective f := range_eq_univ.mp
    ((show IsClopen (range f) from ⟨hc.isClosed_range,ho.isOpen_range⟩).eq_univ
      (by obtain ⟨y,x,h,_⟩ := he; exact ⟨y,x,h⟩))
  let S := {y | ∃! x, f x = y}
  have h₁ : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x,rfl,hx⟩
    obtain ⟨U,hU,hu,hj⟩ := hi x
    have hm : f x ∈ (f '' Uᶜ)ᶜ := by
      rintro ⟨z,hz,he⟩
      exact hz (hx z he ▸ hu)
    filter_upwards [(hc _ hU.isClosed_compl).isOpen_compl.mem_nhds hm] with y hy
    have allMem : ∀ z, f z = y → z ∈ U := by
      intro z hz
      by_contra hn
      exact hy ⟨z,hn,hz⟩
    obtain ⟨w,hw⟩ := hs y
    exact ⟨w,hw,fun z hz => hj (allMem _ hz) (allMem _ hw) (hz.trans hw.symm)⟩
  have h₂ : IsClosed S := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨x,hx⟩ := hs y
    have h : ∃ z, f z = y ∧ z ≠ x := by
      by_contra! hn
      exact hy ⟨x,hx,hn⟩
    obtain ⟨z,hz,he⟩ := h
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation he
    filter_upwards [(ho _ hU).mem_nhds ⟨z,hu,hz⟩,(ho _ hV).mem_nhds ⟨x,hv,hx⟩]
      with y hy₁ hy₂
    obtain ⟨u,hu',e⟩ := hy₁
    obtain ⟨v,hv',e'⟩ := hy₂
    intro he'
    have heq := ExistsUnique.unique he' e e'
    exact disjoint_left.mp hd hu' (heq.symm ▸ hv')
  have hall := (show IsClopen S from ⟨h₂,h₁⟩).eq_univ he
  exact ⟨fun x y e => ExistsUnique.unique
    (show ∃! z, f z = f y from show f y ∈ S by rw [hall]; trivial) e rfl,hs⟩

lemma closed_of_compact_support {f : E 5 → E 5} (hs : Continuous f)
    (hf : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = x) : IsClosedMap f := by
  obtain ⟨R,hR⟩ := hf
  intro S hS
  have he : f '' S = f '' (S ∩ closedBall 0 (R+1)) ∪ (S ∩ (ball 0 (R+1))ᶜ) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases h : x ∈ closedBall 0 (R+1)
      · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
      · rw [mem_closedBall,dist_zero_right,not_le] at h
        rw [hR x (by linarith)]
        exact Or.inr ⟨hx,by rw [mem_compl_iff,mem_ball,dist_zero_right]; linarith⟩
    · rintro (⟨x,hx,rfl⟩|⟨hy,h⟩)
      · exact ⟨x,hx.1,rfl⟩
      rw [mem_compl_iff,mem_ball,dist_zero_right] at h
      exact ⟨y,hy,hR _ (by linarith)⟩
  rw [he]
  exact (((isCompact_closedBall _ _).inter_left hS).image hs).isClosed.union
    (hS.inter isOpen_ball.isClosed_compl)

theorem of_compact_support {f : E 5 → E 5} (hs : ContDiff ℝ ∞ f)
    (hi : ∀ x, Injective (fderiv ℝ f x)) (hf : ∃ R : ℝ, ∀ x, R < ‖x‖ → f x = x) :
    ∃ D : Motion 5, (D.map : E 5 → E 5) = f := by
  have hop : IsOpenMap f := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    obtain ⟨A,hA⟩ := Disk.equiv_derivative hs.contDiffAt (hi x)
    exact (hs.contDiffAt.hasStrictFDerivAt hA (by simp)).map_nhds_eq_of_equiv.ge
  have hb : Bijective f := by
    apply bijective_of_closed_open (closed_of_compact_support hs.continuous hf) hop
    · intro x
      obtain ⟨A,hA⟩ := Disk.equiv_derivative hs.contDiffAt (hi x)
      have hd := hs.contDiffAt.hasStrictFDerivAt hA (by simp)
      let a := hd.toOpenPartialHomeomorph f
      exact ⟨a.source,a.open_source,hd.mem_toOpenPartialHomeomorph_source,a.injOn⟩
    · obtain ⟨R,hR⟩ := hf
      obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E 5) R).exists_bound_of_continuousOn
        hs.continuous.continuousOn
      let S := max (max R B) 0 + 1
      have hs' : 0 ≤ S := by unfold S; positivity
      obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty (x := (0:E 5)) (r := S)).mpr hs'
      rw [mem_sphere_zero_iff_norm] at hy
      have hR' : R < ‖y‖ := by
        rw [hy]; exact lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_left _ _)) one_pos
      have hB' : B < ‖y‖ := by
        rw [hy]; exact lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_left _ _)) one_pos
      refine ⟨y,y,hR _ hR',?_⟩
      intro x hx
      rcases lt_or_ge R ‖x‖ with h|h
      · exact (hR _ h).symm.trans hx
      · exact False.elim (hB'.not_ge (hx ▸ hB x (by rwa [mem_closedBall,dist_zero_right])))
  let e := Equiv.ofBijective f hb
  refine ⟨⟨e,hs,?_⟩,rfl⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x,rfl⟩ := hb.surjective y
  exact Disk.smooth_inverse hs.contDiffAt (hi x) (Eventually.of_forall e.left_inv)

end TwoLink.External.Polar.Motion
