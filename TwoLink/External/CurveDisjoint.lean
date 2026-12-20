module

public import TwoLink.External.CurveTwin

/-!
# A single crossing when the two circles are disjoint

Join the two bridges at their common normal parameter. The normal
formulas agree on both sides of the joint, so the resulting arc is
smooth and crosses the first circle exactly once.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]

lemma RegularAt.shift {η : ℝ → X} (hη : ∀ t, RegularAt η t) (L t : ℝ) :
    RegularAt (fun z => η (z-L)) t := by
  let d : Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞ :=
    { toFun z := z-L
      invFun z := z+L
      left_inv z := sub_add_cancel _ _
      right_inv z := add_sub_cancel_right _ _
      contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  change RegularAt (η ∘ d) t
  refine ⟨(hη _).1.comp t (d.contMDiff_toFun t),?_⟩
  rw [mfderiv_comp (f := (d : ℝ → ℝ)) t ((hη _).1.mdifferentiableAt (by simp))
    ((d.contMDiff_toFun t).mdifferentiableAt (by simp))]
  exact (hη _).2.comp ((d.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective

namespace Tube

variable {T U : Tube X} {a b c : Sphere 1} {γ η : ℝ → X} {L M : ℝ}

def concatenate (γ η : ℝ → X) (L t : ℝ) : X := if t < L then γ t else η (t-L)

section

variable (h : Disjoint T.trace U.trace)
  (hγ : U.Bridge T a b (T.traceᶜ ∩ U.traceᶜ) L γ)
  (hη : T.Bridge U b c (Slit.off γ L (T.traceᶜ ∩ U.traceᶜ)) M η)

include hγ hη

lemma concatenate_middle :
    ∀ᶠ t in 𝓝 L, concatenate γ η L t = T.map (b,t-L) := by
  have hd : Tendsto (fun t : ℝ => t-L) (𝓝 L) (𝓝 0) := by
    simpa using! (continuousAt_id.sub (continuousAt_const (y := L))).tendsto (x := L)
  filter_upwards [hγ.right,hd.eventually hη.left] with t ht ht'
  unfold concatenate
  split_ifs
  · exact ht
  · exact ht'

lemma concatenate_regular (t : ℝ) : RegularAt (concatenate γ η L) t := by
  rcases lt_trichotomy t L with ht|rfl|ht
  · apply (hγ.regular t).congr
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact ite_eq_left hs
  · exact (hγ.regular t).congr ((show concatenate γ η t =ᶠ[𝓝 t] fun u => T.map (b,u-t)
      from concatenate_middle hγ hη).trans (EventuallyEq.symm hγ.right))
  · apply (RegularAt.shift hη.regular L t).congr
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ite_eq_right (le_of_lt hs).not_gt

lemma concatenate_inj (hne : c ≠ a) : InjOn (concatenate γ η L) (Icc 0 (L+M)) := by
  have aux {s t} (hs : s ∈ Ico 0 L) (ht : t ∈ Icc L (L+M)) : γ s ≠ η (t-L) := by
    intro he
    have h₀ := hs.1
    have h₁ := hs.2
    rcases ht.1.eq_or_lt with h₂|h₂
    · rw [← h₂,sub_self,hη.start,← hγ.stop] at he
      exact h₁.ne (hγ.inj (Ico_subset_Icc_self hs) (right_mem_Icc.mpr hγ.pos.le) he)
    rcases ht.2.lt_or_eq with h₃|h₃
    · exact (hη.inside (show t-L ∈ Ioo 0 M from ⟨by linarith,by linarith⟩)).2
        ⟨s,Ico_subset_Icc_self hs,he⟩
    · rw [h₃,add_sub_cancel_left,hη.stop] at he
      rcases h₀.eq_or_lt with e|e
      · rw [← e,hγ.start] at he
        exact hne (U.core_injective he).symm
      · exact (hγ.inside (show s ∈ Ioo 0 L from ⟨e,h₁⟩)).2 ⟨_,he.symm⟩
  intro s hs t ht he
  unfold concatenate at he
  split_ifs at he with h₁ h₂ h₃
  · exact hγ.inj ⟨hs.1,h₁.le⟩ ⟨ht.1,h₂.le⟩ he
  · exact (aux ⟨hs.1,h₁⟩ ⟨le_of_not_gt h₂,ht.2⟩ he).elim
  · exact (aux ⟨ht.1,h₃⟩ ⟨le_of_not_gt h₁,hs.2⟩ he.symm).elim
  · have hj := hη.inj (show s-L ∈ Icc 0 M from ⟨by linarith,by linarith [hs.2]⟩)
      (show t-L ∈ Icc 0 M from ⟨by linarith,by linarith [ht.2]⟩) he
    exact sub_left_inj.mp hj

include h

lemma concatenate_bridge (hne : c ≠ a) : U.Bridge U a c U.traceᶜ (L+M) (concatenate γ η L) := by
  refine ⟨add_pos hγ.pos hη.pos,concatenate_inj hγ hη hne,concatenate_regular hγ hη,?_,?_,?_⟩
  · intro t ht
    rcases lt_trichotomy t L with h₁|rfl|h₁
    · rw [concatenate,ite_eq_left h₁]
      exact (hγ.inside (show t ∈ Ioo 0 L from ⟨ht.1,h₁⟩)).2
    · rw [concatenate,ite_eq_right (lt_irrefl _),sub_self,hη.start]
      exact disjoint_left.mp h (T.core_mem b)
    · rw [concatenate,ite_eq_right h₁.not_gt]
      exact (hη.inside (show t-L ∈ Ioo 0 M from
        ⟨sub_pos.mpr h₁,by linarith [ht.2]⟩)).1.2
  · filter_upwards [Iio_mem_nhds hγ.pos,hγ.left] with t ht he
    rw [concatenate,ite_eq_left (show t < L from ht),he]
  · have hd : Tendsto (fun t : ℝ => t-L) (𝓝 (L+M)) (𝓝 M) := by
      simpa using! ((continuousAt_id (x := L+M)).sub (continuousAt_const (y := L))).tendsto
    filter_upwards [Ioi_mem_nhds (show L < L+M from lt_add_of_pos_right _ hη.pos),
      hd.eventually hη.right] with t ht he
    rw [concatenate,ite_eq_right (le_of_lt ht).not_gt,he,sub_sub]

lemma concatenate_crosses {t : ℝ} (ht : t ∈ Icc 0 (L+M)) :
    concatenate γ η L t ∈ T.trace ↔ t = L := by
  rcases lt_trichotomy t L with h₁|rfl|h₁
  · rw [concatenate,ite_eq_left h₁]
    apply iff_of_false _ h₁.ne
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,hγ.start]
      exact disjoint_right.mp h (U.core_mem a)
    exact (hγ.inside (show t ∈ Ioo 0 L from ⟨e,h₁⟩)).1
  · rw [concatenate,ite_eq_right (lt_irrefl _),sub_self,hη.start]
    exact iff_of_true (T.core_mem b) rfl
  · rw [concatenate,ite_eq_right h₁.not_gt]
    apply iff_of_false _ h₁.ne'
    rcases ht.2.lt_or_eq with e|e
    · exact (hη.inside (show t-L ∈ Ioo 0 M from ⟨sub_pos.mpr h₁,by linarith⟩)).1.1
    · rw [e,add_sub_cancel_left,hη.stop]
      exact disjoint_right.mp h (U.core_mem c)

end


variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

theorem aligned_bridge (h : Disjoint T.trace U.trace) (hT : T.Smooth) (hU : U.Smooth)
    (hp : T.Aligned U) (a : Sphere 1) :
    ∃ c L γ, c ≠ a ∧ U.Bridge U a c U.traceᶜ L γ ∧ ∃ t ∈ Ioo 0 L, ∃ b : Sphere 1,
      (∀ u ∈ Icc 0 L, γ u ∈ T.trace ↔ u = t) ∧
      ∀ᶠ u in 𝓝 t, γ u = T.map (b,u-t) := by
  obtain ⟨b,L,γ,hγ⟩ := first_bridge h hT hU hp a
  obtain ⟨c,M,η,hne,hη⟩ := second_bridge h hT hU hp hγ
  exact ⟨c,L+M,_,hne,concatenate_bridge h hγ hη hne,L,
    ⟨hγ.pos,lt_add_of_pos_right _ hη.pos⟩,b,fun _ => concatenate_crosses h hγ hη,
    concatenate_middle hγ hη⟩

/-- For disjoint nonseparating circles the start parameter on U can
be prescribed. The auxiliary arc passes normally through T once. -/
theorem arc_disjoint (h : Disjoint T.trace U.trace) (hT : T.Smooth) (hU : U.Smooth)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) (a : Sphere 1) :
    ∃ c : Sphere 1, c ≠ a ∧ ∃ L : ℝ, 0 < L ∧ ∃ γ : ℝ → X, InjOn γ (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 2) ∞ γ t ∧
        Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) γ t)) ∧
      MapsTo γ (Ioo 0 L) U.traceᶜ ∧
      (∀ᶠ u in 𝓝 0, γ u = U.map (a,u)) ∧
      (∀ᶠ u in 𝓝 L, γ u = U.map (c,u-L)) ∧
      ∃ t ∈ Ioo 0 L, ∃ b : Sphere 1,
        (∀ u ∈ Icc 0 L, γ u ∈ T.trace ↔ u = t) ∧
        ((∀ᶠ u in 𝓝 t, γ u = T.map (b,u-t)) ∨
          ∀ᶠ u in 𝓝 t, γ u = T.map (b,-(u-t))) := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (E 2) X
  rcases aligned_or_flip h ht hu with hp|hp
  · obtain ⟨c,L,γ,hc,hγ,t,h₁,b,he,hb⟩ := aligned_bridge h hT hU hp a
    exact ⟨c,hc,L,hγ.pos,γ,hγ.inj,fun u _ => hγ.regular u,hγ.inside,hγ.left,hγ.right,
      t,h₁,b,he,Or.inl hb⟩
  · obtain ⟨c,L,γ,hc,hγ,t,h₁,b,he,hb⟩ :=
      aligned_bridge (by rwa [flip_trace]) hT.flip hU hp a
    rw [flip_trace] at he
    exact ⟨c,hc,L,hγ.pos,γ,hγ.inj,fun u _ => hγ.regular u,hγ.inside,hγ.left,hγ.right,
      t,h₁,b,he,Or.inr hb⟩

end Tube
end TwoLink.External.Curve
