module

public import TwoLink.External.CurveCount
public import TwoLink.External.CurveDisjoint

/-!
# Splitting the intersection count into two proper parts

If the two endpoints lie in different gaps, each complementary
interval contains at least one crossing. We also choose the central
parameter of the wide fibre away from the finite set of crossings.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] {T U : Tube X}
  {a b : Sphere 1} {W : Window} {d : ℝ}

lemma round_inj (U : Tube X) (b : Sphere 1) : InjOn (U.round b) (Ico 0 1) := by
  intro x hx y hy he
  exact rotate_inj (by linarith [hx.2,hy.1]) (by linarith [hy.2,hx.1]) (U.core_injective he)

lemma finite_round (ht : (T.trace ∩ U.trace).Finite) (b : Sphere 1) :
    (T.hits (Ico 0 1) (U.round b)).Finite :=
  by
    have hm : MapsTo (U.round b) (T.hits (Ico 0 1) (U.round b)) (T.trace ∩ U.trace) :=
      fun _ h => ⟨h.2,U.core_mem _⟩
    exact ht.of_injOn hm ((U.round_inj b).mono inter_subset_left)

lemma choose_window (ht : (T.trace ∩ U.trace).Finite) (hne : b ≠ a) :
    ∃ W : Window, rotate W.d b = a ∧ U.round b W.m ∉ T.trace := by
  obtain ⟨d,⟨hd,hs⟩,he⟩ := rotate_rep b a
  have hp := hd.lt_of_ne (fun h => hne (by simpa [← h] using he))
  have h : max 0 (d-1/2) < min d (1/2) :=
    max_lt (lt_min hp (by norm_num)) (lt_min (by linarith) (by linarith))
  obtain ⟨m,⟨hm,hm'⟩,hn⟩ := (Ioo_infinite h).exists_notMem_finite (finite_round ht b)
  obtain ⟨hl,hl'⟩ := max_lt_iff.mp hm
  obtain ⟨hr,hr'⟩ := lt_min_iff.mp hm'
  exact ⟨⟨d,m,hl,hr,hr',by linarith⟩,he,fun hv => hn ⟨⟨hl.le,hr.trans hs⟩,hv⟩⟩

lemma split_count (ht : (T.trace ∩ U.trace).Finite) (b : Sphere 1) (W : Window) :
    (T.hits (Icc 0 W.d) (U.round b)).Finite ∧
    (T.hits (Ioo W.d 1) (U.round b)).Finite ∧
    (T.trace ∩ U.trace).ncard = (T.hits (Icc 0 W.d) (U.round b)).ncard +
      (T.hits (Ioo W.d 1) (U.round b)).ncard := by
  let K := T.hits (Ico 0 1) (U.round b)
  let I := T.hits (Icc 0 W.d) (U.round b)
  let J := T.hits (Ioo W.d 1) (U.round b)
  have he : K = I ∪ J := by
    ext r
    constructor
    · rintro ⟨⟨hl,hr⟩,h⟩
      rcases le_or_gt r W.d with hd|hd
      · exact Or.inl ⟨⟨hl,hd⟩,h⟩
      exact Or.inr ⟨⟨hd,hr⟩,h⟩
    rintro (⟨⟨hl,hr⟩,h⟩|⟨⟨hl,hr⟩,h⟩)
    · exact ⟨⟨hl,hr.trans_lt W.short⟩,h⟩
    exact ⟨⟨W.pos.le.trans hl.le,hr⟩,h⟩
  have hf : K.Finite := finite_round ht b
  have hi : I.Finite := hf.subset (by rw [he];exact subset_union_left)
  have hj : J.Finite := hf.subset (by rw [he];exact subset_union_right)
  have hm : U.round b '' K = T.trace ∩ U.trace := by
    ext x
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨hr.2,U.core_mem _⟩
    rintro ⟨hx,y,rfl⟩
    obtain ⟨r,hr,rfl⟩ := rotate_rep b y
    exact ⟨r,⟨hr,hx⟩,rfl⟩
  have hd : Disjoint I J := disjoint_left.mpr fun _ hi hj => hj.1.1.not_ge hi.1.2
  refine ⟨hi,hj,?_⟩
  rw [← hm,((U.round_inj b).mono (show K ⊆ Ico 0 1 from inter_subset_left)).ncard_image,
    he,ncard_union_eq hd hi hj]

lemma proper_parts (ht : (T.trace ∩ U.trace).Finite)
    (ha : rotate W.d b ∈ U.gaps T) (hb : b ∈ U.gaps T)
    (hne : ¬ JoinedIn (U.gaps T) (rotate W.d b) b) :
    (T.hits (Icc 0 W.d) (U.round b)).ncard < (T.trace ∩ U.trace).ncard ∧
    (T.hits (Ioo W.d 1) (U.round b)).ncard < (T.trace ∩ U.trace).ncard := by
  obtain ⟨hi,hj,he⟩ := split_count ht b W
  have hpath {l r : ℝ} (hl : l ≤ W.d) (hr : W.d ≤ r) (hp : rotate l b = b ∨ rotate r b = b)
      (hh : ∀ t ∈ Icc l r, U.round b t ∉ T.trace) : False := by
    let S := (fun u => rotate u b) '' Icc l r
    have hs : IsPathConnected S :=
      ((convex_Icc l r).isPathConnected (nonempty_Icc.mpr (hl.trans hr))).image
        (rotate_local b).contMDiff.continuous
    have hb' : b ∈ S := hp.elim (fun h => ⟨l,⟨le_rfl,hl.trans hr⟩,h⟩)
      (fun h => ⟨r,⟨hl.trans hr,le_rfl⟩,h⟩)
    apply hne
    apply (hs.joinedIn _ ⟨W.d,⟨hl,hr⟩,rfl⟩ _ hb').mono
    rintro _ ⟨t,ht,rfl⟩
    exact hh t ht
  have h₁ : 0 < (T.hits (Icc 0 W.d) (U.round b)).ncard := by
    rw [ncard_pos hi]
    by_contra h
    exact hpath W.pos.le le_rfl (Or.inl (rotate_zero b)) (fun t ht h' => h ⟨t,ht,h'⟩)
  have h₂ : 0 < (T.hits (Ioo W.d 1) (U.round b)).ncard := by
    rw [ncard_pos hj]
    by_contra h
    apply hpath le_rfl W.short.le (Or.inr (rotate_one b))
    intro t ht h'
    have hl := ht.1.lt_of_ne (fun he => ha (by rw [he];exact h'))
    have hr := ht.2.lt_of_ne (fun he => hb (by simpa [round,he] using h'))
    exact h ⟨t,⟨hl,hr⟩,h'⟩
  omega

end TwoLink.External.Curve.Tube
