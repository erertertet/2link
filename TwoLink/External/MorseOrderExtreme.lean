module

public import TwoLink.External.MorseOrderScalar

/-!
# Arbitrary decrease at a minimum and increase at a maximum

Cut off a scalar change at a level met before the edge of a compact
isolating neighborhood. Other critical points, the rim and all prescribed
local normal forms survive.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f g : X → ℝ} {x y : X} {r : ℝ}

namespace Extreme

variable [IsManifold (𝓡 n) ∞ X] [T2Space X]

theorem adjust (hf : Smooth n f) (hc : Critical n f x) (hm : Nondegenerate n f x)
    (hx : f x ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (h : ∀ᶠ z in 𝓝 x, z ≠ x → 0 < (r-f x)*(f x-f z)) :
    ∃ g, Revalue n f g x r := by
  classical
  let _ := ChartedSpace.locallyCompactSpace (E n) X
  obtain ⟨a,ha,ha'⟩ := exists_between hx.2
  let δ := r-f x
  let u (z : X) := δ*(f x-f z)
  have hu : Continuous u := continuous_const.mul (continuous_const.sub hf.continuous)
  let U := {z | f z ∈ Ioo 0 a ∧ (Critical n f z → z = x) ∧ (z ≠ x → 0 < u z)}
  have hU : U ∈ 𝓝 x := ((isOpen_Ioo.preimage hf.continuous).eventually_mem
    (show f x ∈ Ioo 0 a from ⟨hx.1,ha⟩)).and ((hm.isolated hf hc).and h)
  obtain ⟨K,hk,h₀,hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hU)
  have hs' : K ⊆ U := hs.trans interior_subset
  have hu' : ∀ᶠ d in 𝓝 (0:ℝ), ∀ z ∈ frontier K, 2*d < u z := by
    apply (hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset).eventually_forall_of_forall_eventually
    intro z hz
    have hn := (hs' (hk.isClosed.frontier_subset hz)).2.2 (fun he => hz.2 (he.symm ▸ h₀))
    exact (isOpen_lt (continuous_const.mul continuous_fst) (hu.comp continuous_snd)).eventually_mem
      (show 2*0 < u z by simpa using hn)
  obtain ⟨d,hd,hb⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (hu'.filter_mono nhdsWithin_le_nhds)).exists
  let g := fun z => if z ∈ K then tune (f x) δ d (f z) else f z
  have hi (z : X) (hz : z ∈ interior K) :
      g =ᶠ[𝓝 z] tune (f x) δ d ∘ f := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
    exact ite_eq_left hy
  have ho (z : X) (hz : z ∉ interior K) : g =ᶠ[𝓝 z] f := by
    by_cases hz' : z ∈ K
    · have hh := hb z ⟨subset_closure hz',hz⟩
      filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hh)] with y hy
      unfold g
      split
      · exact far hd (le_of_lt hy)
      rfl
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hz'] with y hy
    exact ite_eq_right hy
  have hg : Smooth n g := by
    intro z
    by_cases hz : z ∈ interior K
    · exact (((smooth _ _ _).contMDiff.comp hf) z).congr_of_eventuallyEq (hi z hz)
    exact (hf z).congr_of_eventuallyEq (ho z hz)
  have bound (z : X) (hz : z ∈ interior K) : g z ∈ Ioo 0 1 := by
    obtain ⟨⟨h₁,h₂⟩,_,h₃⟩ := hs' (interior_subset hz)
    have he : f x+δ = r := add_sub_cancel _ _
    rw [(hi z hz).self_of_nhds,comp_apply]
    apply between hd h₁ (h₂.trans ha') (hr.1.trans_eq he.symm) (he.trans_lt hr.2)
    by_cases he' : z = x
    · simp [he']
    exact (h₃ he').le
  refine ⟨g,hg,?_,?_,?_,?_,?_,a,ha',?_⟩
  · intro z
    by_cases hz : z ∈ interior K
    · exact critical_scalar hf hg (smooth _ _ _) (pos _ _ hd _).ne' (hi z hz)
    apply critical_congr (c := 0) hf hg
    simp only [add_zero]
    exact ho z hz
  · filter_upwards [hi x h₀,hf.continuous.continuousAt.eventually (near hd (f x) δ)]
      with y hy he
    exact hy.trans he
  · intro y hy hn
    exact ho y (fun hm' => hn ((hs' (interior_subset hm')).2.1 hy))
  · intro y hy
    by_cases hm' : y ∈ interior K
    · exact (bound _ hm').1
    exact hy.trans_eq (ho _ hm').self_of_nhds.symm
  · intro y hy
    by_cases hm' : y ∈ interior K
    · exact (bound _ hm').2
    exact (ho _ hm').self_of_nhds.trans_lt hy
  intro y hy
  exact (ho _ (fun h' => (hs' (interior_subset h')).1.2.not_ge hy)).self_of_nhds

end Extreme

namespace Normal

variable (N : Normal n f x)

private lemma strict_near {y : X} (hy : y ∈ N.e.source) (hne : y ≠ x) : N.e y ≠ 0 :=
  fun he => hne (N.e.toPartialEquiv.injOn hy N.mem (he.trans N.zero.symm))

lemma strict_min (h : N.index = 0) : ∀ᶠ y in 𝓝 x, y ≠ x → f x < f y := by
  filter_upwards [N.e.open_source.mem_nhds N.mem] with y hy hn
  have hs : Subsingleton (E N.index) := by rw [h]; infer_instance
  have hz : (N.e y).1 = 0 := Subsingleton.elim _ _
  have hp : (N.e y).2 ≠ 0 := fun he => N.strict_near hy hn (Prod.ext hz he)
  rw [N.formula _ hy,hz]
  simp [hp]

lemma strict_max (h : N.index = n) : ∀ᶠ y in 𝓝 x, y ≠ x → f y < f x := by
  filter_upwards [N.e.open_source.mem_nhds N.mem] with y hy hn
  have hs : Subsingleton (E (n-N.index)) := by rw [h,Nat.sub_self]; infer_instance
  have hz : (N.e y).2 = 0 := Subsingleton.elim _ _
  have hp : (N.e y).1 ≠ 0 := fun he => N.strict_near hy hn (Prod.ext he hz)
  rw [N.formula _ hy,hz]
  simp [hp]

variable [IsManifold (𝓡 n) ∞ X] [T2Space X]

theorem lower (h : N.index = 0) (hf : Smooth n f)
    (hc : Critical n f x) (hm : Nondegenerate n f x) (hx : f x < 1)
    (hr : r ∈ Ioo 0 (f x)) : ∃ g, Revalue n f g x r := by
  refine Extreme.adjust hf hc hm ⟨hr.1.trans hr.2,hx⟩ ⟨hr.1,hr.2.trans hx⟩ ?_
  filter_upwards [N.strict_min h] with y hy hn
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hr.2) (sub_neg.mpr (hy hn))

theorem raise (h : N.index = n) (hf : Smooth n f)
    (hc : Critical n f x) (hm : Nondegenerate n f x) (hx : 0 < f x)
    (hr : r ∈ Ioo (f x) 1) : ∃ g, Revalue n f g x r := by
  refine Extreme.adjust hf hc hm ⟨hx,hr.1.trans hr.2⟩ ⟨hx.trans hr.1,hr.2⟩ ?_
  filter_upwards [N.strict_max h] with y hy hn
  exact mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr (hy hn))

end Normal
end TwoLink.External.Morse
