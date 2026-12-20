module

public import TwoLink.External.CurveBanks

/-!
# Paths between prescribed sides, with a slit removed

Choose the side pairing by labeling points by their path components.
After drawing the first arc, small offsets on the other two sides
still lie in the same path component of the slit complement.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [T2Space X] {T U : Tube X}
  {a b : Sphere 1} {V : Set X}

def Facing (T U : Tube X) (a b : Sphere 1) (V : Set X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ioc 0 r, ∀ v ∈ Ioc 0 r,
    JoinedIn V (T.map (a,u)) (U.map (b,-v))

lemma offsets_component [LocallyPathConnectedSpace X]
    (h : Disjoint T.trace U.trace) (a : Sphere 1) (s : Bool) :
    let S := U.traceᶜ ∩ T.traceᶜ
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → t ∈ half s →
      T.map (a,t) ∈ S ∧ pathComponentIn S (T.map (a,t)) = T.side (pathComponentIn S) s (T.core a) := by
  intro S
  have hS : IsOpen S := U.open_compl.inter T.open_compl
  have hf : LocalOn S (pathComponentIn S) := by
    intro x hx
    filter_upwards [(hS.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)] with y hy _
    exact pathComponentIn_congr hy
  have ha := disjoint_left.mp h (T.core_mem a)
  apply offsets (P := fun z => z ∈ S ∧ pathComponentIn S z = T.side (pathComponentIn S) s (T.core a))
  filter_upwards [U.open_compl.mem_nhds ha,
    T.germ U.open_compl hf s (T.core_mem a) ha] with z hz hg hs
  exact ⟨⟨hz,fun he => half_ne hs (T.scalar_core he)⟩,hg hs⟩

lemma facing [LocallyPathConnectedSpace X] (h : Disjoint T.trace U.trace)
    (he : T.side (pathComponentIn (U.traceᶜ ∩ T.traceᶜ)) true (T.core a) =
      U.side (pathComponentIn (U.traceᶜ ∩ T.traceᶜ)) false (U.core b)) :
    T.Facing U a b (U.traceᶜ ∩ T.traceᶜ) := by
  obtain ⟨r,hr,hr'⟩ := offsets_component h a true
  obtain ⟨s,hs,hs'⟩ := offsets_component h.symm b false
  rw [inter_comm T.traceᶜ U.traceᶜ] at hs'
  refine ⟨min r s,lt_min hr hs,fun u hu v hv => ?_⟩
  have h₁ := hr' u (by rw [abs_of_pos hu.1]; exact hu.2.trans (min_le_left _ _)) hu.1
  have h₂ := hs' (-v) (by rw [abs_neg,abs_of_pos hv.1]; exact hv.2.trans (min_le_right _ _))
    (neg_neg_of_pos hv.1)
  change U.map (b,-v) ∈ pathComponentIn _ _
  rw [h₁.2,he,← h₂.2]
  exact mem_pathComponentIn_self h₂.1

def Aligned (T U : Tube X) : Prop :=
  ∀ a b, U.Facing T a b (T.traceᶜ ∩ U.traceᶜ) ∧ T.Facing U b a (T.traceᶜ ∩ U.traceᶜ)

lemma aligned [LocallyPathConnectedSpace X] (h : Disjoint T.trace U.trace)
    (hp : T.Paired U (pathComponentIn (T.traceᶜ ∩ U.traceᶜ))) : T.Aligned U := by
  intro a b
  have he := hp _ (T.core_mem b) _ (U.core_mem a)
  refine ⟨facing h.symm he.1,?_⟩
  rw [inter_comm T.traceᶜ U.traceᶜ]
  apply facing h
  rw [inter_comm]
  exact he.2

theorem aligned_or_flip [LocallyPathConnectedSpace X] (h : Disjoint T.trace U.trace)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) :
    T.Aligned U ∨ T.flip.Aligned U := by
  let S := T.traceᶜ ∩ U.traceᶜ
  have hS : IsOpen S := T.open_compl.inter U.open_compl
  have hf : LocalOn S (pathComponentIn S) := by
    intro x hx
    filter_upwards [(hS.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)] with y hy _
    exact pathComponentIn_congr hy
  rcases paired_or_flip h hf ht hu with he|he
  · exact Or.inl (aligned h he)
  · exact Or.inr (aligned (by rwa [flip_trace]) (by rw [flip_trace]; exact he))

variable {γ : ℝ → X} {L : ℝ}

lemma endpoint_gap (hγ : Continuous γ) (h₁ : ∀ᶠ t in 𝓝 L, γ t = T.map (b,t-L))
    (he : ∀ t ∈ Ico 0 L, γ t ≠ T.core b) :
    ∀ᶠ z in 𝓝 (T.core b), 0 < T.scalar z → z ∉ γ '' Icc 0 L := by
  obtain ⟨W,hw,ho,hL⟩ := _root_.mem_nhds_iff.mp h₁
  have hc := ((isCompact_Icc : IsCompact (Icc (0:ℝ) L)).inter_right ho.isClosed_compl).image hγ
  have hn : T.core b ∉ γ '' (Icc 0 L ∩ Wᶜ) := by
    rintro ⟨t,⟨ht,ht'⟩,h⟩
    exact he t ⟨ht.1,ht.2.lt_of_ne (fun e => ht' (e.symm ▸ hL))⟩ h
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with z hz hp
  rintro ⟨t,ht,rfl⟩
  have h : γ t = T.map (b,t-L) := hw (by by_contra h'; exact hz ⟨t,⟨ht,h'⟩,rfl⟩)
  rw [h,scalar_map] at hp
  exact hp.not_ge (sub_nonpos.mpr ht.2)


omit [T2Space X] in
lemma Facing.shrink {W : Set X} (h : T.Facing U a b V)
    (ha : ∀ᶠ z in 𝓝 (T.core a), 0 < T.scalar z → z ∈ W)
    (hb : ∀ᶠ z in 𝓝 (U.core b), U.scalar z < 0 → z ∈ W)
    (h' : ∀ x ∈ W, ∀ y ∈ W, JoinedIn V x y → JoinedIn W x y) :
    T.Facing U a b W := by
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨r,hr,hr'⟩ := offsets (P := fun z => z ∈ W) (s := true) ha
  obtain ⟨t,ht,ht'⟩ := offsets (P := fun z => z ∈ W) (s := false) hb
  refine ⟨min s (min r t),lt_min hs (lt_min hr ht),?_⟩
  intro u hu v hv
  obtain ⟨hu₁,hu'⟩ := le_min_iff.mp hu.2
  obtain ⟨hv₁,hv'⟩ := le_min_iff.mp hv.2
  exact h' _ (hr' u (by rw [abs_of_pos hu.1]; exact hu'.trans (min_le_left _ _)) hu.1)
    _ (ht' (-v) (by rw [abs_neg,abs_of_pos hv.1]; exact hv'.trans (min_le_right _ _))
      (neg_neg_of_pos hv.1)) (hs' _ ⟨hu.1,hu₁⟩ _ ⟨hv.1,hv₁⟩)

end TwoLink.External.Curve.Tube
