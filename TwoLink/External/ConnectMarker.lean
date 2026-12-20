module

public import TwoLink.External.ConnectArc

/-!
# Straightening the marking on the joining arc

Along the middle part of the perturbed arc the marking avoids all
disk centers. It deforms there to the positive normal profile,
relative to a neighborhood of both ends of the middle part.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Ends

open scoped Topology ContDiff unitInterval
open Function Set Filter Metric MeridianAttach Connect

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {i : Fin m}
    (A : M.Ends i)

def edge : Set middle := {x | 3/4 ≤ |x.val|}

def along {X : Type} [TopologicalSpace X] (r : X → ℝ) (hc : Continuous r)
    (hp : ∀ x, 0 < r x) : C(X,Off M.a) :=
  (liftDisk M.a i).comp ⟨_,
    (A.J.continuous.comp (hc.prodMk continuous_const)).subtype_mk
      (fun x => A.nonzero (hp x).ne')⟩

def bar (x : middle) : ℝ := min (3/4) (profile x.val)

lemma bar_pos (x : middle) : 0 < bar x := lt_min (by norm_num) (profile_pos x.property)

lemma bar_out {x : middle} (hx : 1/2 ≤ |x.val|) : bar x = profile x.val := by
  apply min_eq_right
  unfold profile
  nlinarith [sq_abs x.val]

lemma bar_in {x : middle} (hx : |x.val| ≤ 1/2) : bar x = 3/4 := by
  apply min_eq_left
  unfold profile
  nlinarith [sq_abs x.val,abs_nonneg x.val]

def reference : C(middle,Off M.a) :=
  A.along (fun x : middle => profile x.val) (by unfold profile;fun_prop)
    (fun x => profile_pos x.property)

def plateau : C(middle,Off M.a) :=
  A.along bar (by unfold bar profile;fun_prop) bar_pos

lemma plateau_out {x : middle} (hx : 1/2 ≤ |x.val|) :
    A.plateau x = A.reference x := by
  apply Subtype.ext
  change disk M.a i (A.J (bar x,0)) = disk M.a i (A.J (profile x.val,0))
  rw [bar_out hx]

lemma plateau_in {x : middle} (hx : |x.val| ≤ 1/2) :
    A.plateau x = A.common := by
  apply Subtype.ext
  change disk M.a i (A.J (bar x,0)) = disk M.a i (A.J (3/4,0))
  rw [bar_in hx]

lemma plateau_rel : A.plateau.HomotopicRel A.reference edge := by
  let r (z : I × middle) := bar z.2 + z.1.val * (profile z.2.val - bar z.2)
  have hc : Continuous r := by unfold r bar profile;fun_prop
  have hp (z : I × middle) : 0 < r z := by
    have he : bar z.2 ≤ profile z.2.val := min_le_right _ _
    exact (bar_pos z.2).trans_le (le_add_of_nonneg_right
      (mul_nonneg z.1.property.1 (sub_nonneg.mpr he)))
  let H := A.along r hc hp
  have h₁ (t : I) (x : middle) (he : r (t,x) = bar x) : H (t,x) = A.plateau x := by
    apply Subtype.ext
    change disk M.a i (A.J (r (t,x),0)) = disk M.a i (A.J (bar x,0))
    rw [he]
  refine ⟨⟨⟨H,fun x => h₁ 0 x (by simp [r]),?_⟩,?_⟩⟩
  · intro x
    apply Subtype.ext
    change disk M.a i (A.J (r (1,x),0)) = disk M.a i (A.J (profile x.val,0))
    simp [r]
  intro t x hx
  apply h₁
  change 3/4 ≤ |x.val| at hx
  simp [r,bar_out (by linarith : 1/2 ≤ |x.val|)]

variable (p : Path A.start A.finish)

def seedMark : C(middle,Off M.a) :=
  M.mapOff.comp ⟨(fun t : middle => ⟨_,A.seed_off p t.property⟩),
    (show ContinuousOn (A.seed p) middle from fun _ ht =>
      (A.seed_continuous p (middle_sub ht)).continuousWithinAt).domRestrict.subtype_mk _⟩

lemma seedMark_out {x : middle} (hx : 1/2 ≤ |x.val|) :
    A.seedMark p x = A.reference x := by
  apply Subtype.ext
  change M.f (A.seed p x.val) = disk M.a i (A.J (profile x.val,0))
  have hs := (profile_small (middle_sub x.property)).le
  rcases le_abs.mp hx with h | h
  · rw [A.seed_right p h]
    exact end_value (A.right _ hs).1
  rw [A.seed_left p (by linarith : x.val ≤ -1/2)]
  exact end_value (A.left _ hs).1


def time (x : middle) : I := projIcc 0 1 zero_le_one (x.val+1/2)

lemma seedMark_in {x : middle} (hx : |x.val| ≤ 1/2) :
    A.seedMark p x = M.mapOff (p (time x)) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have ht : x.val+1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  apply Subtype.ext
  change M.f (A.seed p x.val) = M.f (p (time x)).val
  rw [A.seed_mid p (by linarith : -1/2 ≤ x.val) hr,p.extend_apply ht,time,projIcc_of_mem _ ht]

theorem seed_relative (hn : Null M.mapOff p A.common) :
    (A.seedMark p).HomotopicRel A.reference edge := by
  obtain ⟨q,hq,⟨H⟩⟩ := hn
  have hc : Continuous time := continuous_projIcc.comp (continuous_subtypeVal.add continuous_const)
  let F (z : I × middle) :=
    if |z.2.val| ≤ 1/2 then H (z.1,time z.2) else A.reference z.2
  have hs : Continuous F := by
    apply continuous_if_le (continuous_snd.subtypeVal.abs) continuous_const
      (H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))).continuousOn
      (A.reference.continuous.comp continuous_snd).continuousOn
    rintro ⟨t,x⟩ hx
    change |x.val| = 1/2 at hx
    change H (t,time x) = A.reference x
    rw [← A.plateau_out hx.symm.le,A.plateau_in hx.le]
    have he : time x = 0 ∨ time x = 1 := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp hx with h | h
      · right
        rw [time,h,show (1:ℝ)/2 + 1/2 = 1 by norm_num,projIcc_right]
        rfl
      left
      rw [time,h,neg_add_cancel,projIcc_left]
      rfl
    rcases he with he | he
    · rw [he,H.source,← q.source]
      exact hq _
    rw [he,H.target,← q.target]
    exact hq _
  apply ContinuousMap.HomotopicRel.trans _ A.plateau_rel
  refine ⟨⟨⟨⟨F,hs⟩,?_,?_⟩,?_⟩⟩
  · intro x
    change F (0,x) = _
    unfold F
    split
    · rename_i hx
      exact (H.map_zero_left (time x)).trans (A.seedMark_in _ hx).symm
    rename_i hx
    exact (A.seedMark_out p (le_of_not_ge hx)).symm
  · intro x
    change F (1,x) = _
    unfold F
    split
    · rename_i hx
      exact (H.map_one_left (time x)).trans ((hq _).trans (A.plateau_in hx).symm)
    rename_i hx
    exact (A.plateau_out (le_of_not_ge hx)).symm
  intro t x hx
  change 3/4 ≤ |x.val| at hx
  change F (t,x) = A.seedMark p x
  rw [A.seedMark_out _ (by linarith : 1/2 ≤ |x.val|)]
  exact ite_eq_right (by linarith : ¬|x.val| ≤ 1/2)

namespace Arc

variable {A} (B : A.Arc)

def mark : C(middle,Off M.a) :=
  M.mapOff.comp ⟨(fun t : middle => ⟨_,B.off t.property⟩),
    (show ContinuousOn B.g middle from fun x ht =>
      (B.smooth x (middle_sub ht)).continuousAt.continuousWithinAt).domRestrict.subtype_mk _⟩

theorem relative : B.mark.HomotopicRel A.reference edge := by
  apply ContinuousMap.HomotopicRel.trans _ (A.seed_relative B.p B.null)
  apply ContinuousMap.HomotopicRel.symm
  have hc : Continuous (fun t : middle => A.seed B.p t.val) :=
    (show ContinuousOn (A.seed B.p) middle from fun _ ht =>
      (A.seed_continuous B.p (middle_sub ht)).continuousWithinAt).domRestrict
  have hd : Continuous (fun t : middle => B.g t.val) :=
    (show ContinuousOn B.g middle from fun x ht =>
      (B.smooth x (middle_sub ht)).continuousAt.continuousWithinAt).domRestrict
  let H : C(I × middle,M.Exterior) := ⟨(fun z => ⟨_,B.clear _ z.2.property z.1⟩),
    ((hc.comp continuous_snd).add (continuous_fst.subtypeVal.smul
      ((hd.comp continuous_snd).sub (hc.comp continuous_snd)))).subtype_mk _⟩
  refine ⟨⟨⟨M.mapOff.comp H,?_,?_⟩,?_⟩⟩
  · intro x
    apply congrArg M.mapOff
    apply Subtype.ext
    change A.seed B.p x.val + ((0 : I) : ℝ) • _ = A.seed B.p x.val
    simp
  · intro x
    apply congrArg M.mapOff
    apply Subtype.ext
    change A.seed B.p x.val + ((1 : I) : ℝ) • _ = B.g x.val
    simp
  intro t x hx
  change M.mapOff (H (t,x)) = M.mapOff ⟨_,A.seed_off B.p x.property⟩
  apply congrArg M.mapOff
  apply Subtype.ext
  change A.seed B.p x.val + t.val • (B.g x.val - A.seed B.p x.val) = A.seed B.p x.val
  rw [B.fixed _ hx,sub_self,smul_zero,add_zero]

end Arc

end TwoLink.External.Meridian.Trace.Ends
