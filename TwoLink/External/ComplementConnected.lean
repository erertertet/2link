module

public import TwoLink.External.ComplementFacts

/-!
# Paths avoiding the link

Move each point of the link to a nonzero normal coordinate, keeping every
other point fixed. This operation need not be continuous. Subdivision
only uses the displaced endpoints of each small path. The endpoints in
one tube can always be joined inside the punctured tube.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.ProductTube

open scoped Classical unitInterval

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L)

lemma in_chart {x : Sphere 4} (hx : x ∈ L.carrier) : x ∈ T.chart.target := by
  obtain ⟨i,z,rfl⟩ := Set.mem_iUnion.mp hx
  rw [← T.zero]
  exact T.chart.map_source (by rw [T.source]; trivial)

def away (v : E 2) (x : Sphere 4) : Sphere 4 :=
  if x ∈ L.carrier then T.chart ((T.chart.symm x).1,v) else x

lemma away_fix (v : E 2) {x : Sphere 4} (hx : x ∈ L.carrierᶜ) : T.away v x = x :=
  ite_eq_right hx

lemma away_chart {v : E 2} (hv : v ≠ 0) {x : Sphere 4} (hx : x ∈ T.chart.target) :
    ∃ w : ↥({0}ᶜ : Set (E 2)), T.chart ((T.chart.symm x).1,w.val) = T.away v x := by
  by_cases h : x ∈ L.carrier
  · exact ⟨⟨v,hv⟩,(ite_eq_left h).symm⟩
  exact ⟨⟨_,T.ne_zero ⟨x,h⟩ hx⟩,(T.chart.right_inv hx).trans (T.away_fix v h).symm⟩

lemma join_away {v : E 2} (hv : v ≠ 0) {x y : Sphere 4} (p : Path x y)
    (hp : Set.range p ⊆ T.chart.target) : JoinedIn L.carrierᶜ (T.away v x) (T.away v y) := by
  let V := ↥({0}ᶜ : Set (E 2))
  have : SimplyConnectedSpace (Sphere 2) := simplyConnected_sphere (by decide)
  have : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
      norm_num) _)
  have hc : ContinuousOn (fun x => (T.chart.symm x).1.1) (Set.range p) :=
    (T.chart.continuousOn_symm.mono hp).fst.fst
  have hi := (isPreconnected_range p.continuous).constant hc ⟨0,p.source⟩ ⟨1,p.target⟩
  obtain ⟨w,hw⟩ := T.away_chart hv (hp ⟨0,p.source⟩)
  obtain ⟨u,hu⟩ := T.away_chart hv (hp ⟨1,p.target⟩)
  let f (z : Sphere 2 × V) := T.chart (((T.chart.symm x).1.1,z.1),z.2.val)
  have hf : Continuous f := T.cont.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd.subtypeVal)
  have hc' : IsPathConnected (Set.range f) := isPathConnected_range hf
  have he : Set.range f ⊆ L.carrierᶜ := by
    rintro _ ⟨z,rfl⟩
    exact (T.off_link _ _).mpr z.2.property
  refine (hc'.joinedIn _ ?_ _ ?_).mono he
  · exact ⟨((T.chart.symm x).1.2,w),hw⟩
  · exact ⟨((T.chart.symm y).1.2,u),by unfold f; rw [hi]; exact hu⟩

include T in
theorem connected (hm : 2 ≤ m) : PathConnectedSpace L.Complement := by
  have : SimplyConnectedSpace (Sphere 4) := simplyConnected_sphere (by decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : E 2)
  obtain ⟨a⟩ := complement_nonempty hm L
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine ⟨a.val,a.property,?_⟩
  intro z hz
  let p := PathConnectedSpace.somePath a.val z
  rw [← T.away_fix v a.property,← T.away_fix v hz]
  apply path_induction (fun b : Bool => if b then L.carrierᶜ else T.chart.target)
    (by intro i; split
        · exact isOpen_complement L
        · exact T.chart.open_target) ?_
    (fun x y _ => JoinedIn L.carrierᶜ (T.away v x) (T.away v y)) ?_ ?_ p
  · intro x
    by_cases hx : x ∈ L.carrier
    · exact ⟨false,T.in_chart hx⟩
    exact ⟨true,hx⟩
  · intro i x y q h
    cases i
    · exact T.join_away hv q h
    · rw [T.away_fix v (h ⟨0,q.source⟩),T.away_fix v (h ⟨1,q.target⟩)]
      exact ⟨q,fun t => h ⟨t,rfl⟩⟩
  · exact fun _ _ _ _ _ h k => h.trans k

end TwoLink.External.ProductTube
