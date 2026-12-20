module

public import TwoLink.External.EngulfPush
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Moving a compact family of disjoint straight intervals

The lengths and directions may vary, with a smooth ambient extension of the
velocity along the intervals. A short extension behind each base point
provides room for the motion to stop.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Metric Function Polar Topology
open scoped ContDiff

variable {p : ℕ} {U K : Set (E 5)} {B : Set (E p)}

def tracks (B : Set (E p)) (h : E p → ℝ) : Set (E p × ℝ) :=
  {z | z.1 ∈ B ∧ z.2 ∈ Icc (0:ℝ) (h z.1)}

def strip (B : Set (E p)) := B ×ˢ Icc (-1:ℝ) 1

structure Family (B : Set (E p)) where
  compact : IsCompact B
  h : E p → ℝ
  ch : Continuous h
  bh : ∀ x, h x ∈ Icc 0 1
  F : E p × ℝ → E 5
  cont : ContinuousOn F (strip B)
  inj : InjOn F (strip B)
  V : E 5 → E 5
  smooth : ContDiff ℝ ∞ V
  shift : ∀ x ∈ B, ∀ t ∈ Icc (-1:ℝ) 1, ∀ δ : ℝ,
    F (x,t) - δ • V (F (x,t)) = F (x,t-δ)

variable (P : Family B)

theorem Family.compact_tracks {D : Set (E p)} (hD : IsCompact D) :
    IsCompact (tracks D P.h) := by
  have he : tracks D P.h =
      (D ×ˢ Icc (0:ℝ) 1) ∩ {z | z.2 ≤ P.h z.1} := by
    ext z
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans (P.bh z.1).2⟩,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [he]
  exact (hD.prod isCompact_Icc).inter_right (isClosed_le continuous_snd (P.ch.comp continuous_fst))

theorem Family.in_strip {D : Set (E p)} (hD : D ⊆ B) : tracks D P.h ⊆ strip B :=
  fun z h => ⟨hD h.1,(neg_nonpos.mpr zero_le_one).trans h.2.1,h.2.2.trans (P.bh z.1).2⟩

def Family.missing (U : Set (E 5)) :=
  {x ∈ B | ∃ t ∈ Icc 0 (P.h x), P.F (x,t) ∉ U}

theorem Family.compact_missing (ho : IsOpen U) :
    IsCompact (P.missing U) := by
  have he : P.missing U = Prod.fst '' (tracks B P.h ∩ P.F ⁻¹' Uᶜ) := by
    ext x
    constructor
    · rintro ⟨hx,t,ht,h⟩
      exact ⟨(x,t),⟨⟨hx,ht⟩,h⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨⟨hx,ht⟩,h⟩,rfl⟩
      exact ⟨hx,t,ht,h⟩
  rw [he]
  have hc := P.compact_tracks P.compact
  exact (hc.of_isClosed_subset
    ((P.cont.mono (P.in_strip Subset.rfl)).preimage_isClosed_of_isClosed
      hc.isClosed ho.isClosed_compl) inter_subset_left).image continuous_fst

theorem Family.below (ho : IsOpen U) (h : ∀ x ∈ B, P.F (x,0) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε ≤ 1 ∧
      ∀ x ∈ B, ∀ t ∈ Icc (-(2*ε)) 0, P.F (x,t) ∈ U := by
  let bad := strip B ∩ P.F ⁻¹' Uᶜ
  have hc : IsClosed bad := P.cont.preimage_isClosed_of_isClosed
    (P.compact.prod isCompact_Icc).isClosed ho.isClosed_compl
  have hs : B ×ˢ ({0} : Set ℝ) ⊆ badᶜ := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩ he
    change t = 0 at ht
    subst t
    exact he.2 (h x hx)
  obtain ⟨_,W,_,hw,hb,h0,ht⟩ := generalized_tube_lemma P.compact isCompact_singleton
    hc.isOpen_compl hs
  obtain ⟨r,hr,hrw⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h0 (mem_singleton _)))
  let ε := min r 1 / 3
  have he : 2*ε ≤ 1 := by unfold ε; linarith [min_le_right r 1]
  refine ⟨ε,by unfold ε; positivity,he,fun x hx t htv => ?_⟩
  by_contra hn
  apply ht (a := (x,t)) ⟨hb hx,hrw ?_⟩ ⟨⟨hx,by linarith [htv.1],htv.2.trans zero_le_one⟩,hn⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos htv.2]
  unfold ε at htv
  linarith [htv.1,min_le_left r 1]

structure Cut (P : Family B) (U K : Set (E 5)) where
  ε : ℝ
  pos : 0 < ε
  le : 2*ε ≤ 1
  below : ∀ x ∈ B, ∀ t ∈ Icc (-(2*ε)) 0, P.F (x,t) ∈ U
  b : E 5 → ℝ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  bounds : ∀ z, b z ∈ Icc 0 1
  one : ∀ x ∈ P.missing U, ∀ t ∈ Icc 0 (P.h x), b (P.F (x,t)) = 1
  stop : ∀ x ∈ B, ∀ t ∈ Icc (-1) (-ε), b (P.F (x,t)) = 0
  fixed : ∀ x ∈ K, b x = 0

theorem Family.exists_cut (ho : IsOpen U) (h : ∀ x ∈ B, P.F (x,0) ∈ U)
    (hf : IsClosed K) (avoid : ∀ x ∈ P.missing U, ∀ t ∈ Icc 0 (P.h x), P.F (x,t) ∉ K) :
    Nonempty (Cut P U K) := by
  obtain ⟨ε,hε,he,hb⟩ := P.below ho h
  let T := P.F '' tracks (P.missing U) P.h
  have hT : IsCompact T :=
    (P.compact_tracks (P.compact_missing ho)).image_of_continuousOn
      (P.cont.mono (P.in_strip fun _ h => h.1))
  obtain ⟨R,hR⟩ := hT.isBounded.subset_ball 0
  let A := B ×ˢ Icc (-1) (-ε)
  have hsA : A ⊆ strip B := prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith))
  have hA : IsCompact (P.F '' A) :=
    (P.compact.prod isCompact_Icc).image_of_continuousOn (P.cont.mono hsA)
  let S := ball (0:E 5) R ∩ Kᶜ ∩ (P.F '' A)ᶜ
  have hs : IsOpen S :=
    (isOpen_ball.inter hf.isOpen_compl).inter hA.isClosed.isOpen_compl
  have sub : T ⊆ S := by
    rintro z hz
    have hRz := hR hz
    obtain ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩ := hz
    refine ⟨⟨hRz,avoid x hx t ht⟩,?_⟩
    rintro ⟨q,hq,hq'⟩
    have heq := P.inj (hsA hq) (P.in_strip (D := B) Subset.rfl
      (a := (x,t)) ⟨hx.1,ht⟩) hq'
    subst q
    have : t ≤ -ε := hq.2.2
    linarith [ht.1]
  obtain ⟨b,hsm,hb',hsup,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hs hT.isClosed sub
  have hn {z} (hz : z ∉ S) : b z = 0 := notMem_support.mp (hsup.symm ▸ hz)
  refine ⟨⟨ε,hε,he,hb,b,hsm,HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) ?_,fun z => hb' (mem_range_self z),?_,?_,?_⟩⟩
  · rw [hsup]
    exact fun _ hz => ball_subset_closedBall hz.1.1
  · exact fun x hx t ht' => (h1 _).mp ⟨(x,t),⟨hx,ht'⟩,rfl⟩
  · exact fun x hx t ht' => hn fun hz => hz.2 ⟨(x,t),⟨hx,ht'⟩,rfl⟩
  · exact fun x hx => hn fun hz => hz.1.2 hx


variable {P : Family B} (C : Cut P U K)

def Cut.field (z : E 5) := C.b z • P.V z

def Cut.shift (δ : ℝ) (z : E 5) := z - δ • C.field z

theorem Cut.smooth_field : ContDiff ℝ ∞ C.field := C.smooth.smul P.smooth

theorem Cut.compact_field : HasCompactSupport C.field :=
  C.compact.smul_right (f' := P.V)

theorem Cut.finite (δ : ℝ) : ∃ R : ℝ, ∀ z, R < ‖z‖ → C.shift δ z = z := by
  obtain ⟨R,hR⟩ := C.compact_field.isCompact.isBounded.subset_ball 0
  refine ⟨R,fun z hz => ?_⟩
  have h : C.field z = 0 := by
    by_contra hn
    have hm := hR (subset_tsupport C.field (mem_support.mpr hn))
    rw [mem_ball,dist_zero_right] at hm
    exact hm.not_ge hz.le
  rw [shift,h,smul_zero,sub_zero]

theorem Cut.regular {δ : ℝ} {x : E 5} (h : ‖δ • fderiv ℝ C.field x‖ < 1) :
    Injective (fderiv ℝ (C.shift δ) x) := by
  let L := δ • fderiv ℝ C.field x
  have hd : HasFDerivAt (C.shift δ) (ContinuousLinearMap.id ℝ (E 5) - L) x :=
    (hasFDerivAt_id _).sub
      ((C.smooth_field.differentiable (by simp) x).hasFDerivAt.const_smul δ)
  rw [hd.fderiv,injective_iff_map_eq_zero]
  intro a ha
  change a - L a = 0 at ha
  by_contra hn
  have he := (L.le_opNorm a).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h)
  exact he.ne (congrArg norm (sub_eq_zero.mp ha).symm)

theorem Cut.small : ∃ δ : ℝ, 0 < δ ∧ δ ≤ C.ε ∧
    ∃ D : Motion 5, (D.map : E 5 → E 5) = C.shift δ := by
  obtain ⟨L,hL⟩ := (C.compact_field.fderiv ℝ).exists_bound_of_continuous
    (C.smooth_field.continuous_fderiv (by simp))
  let δ := min C.ε (1 / (|L| + 1))
  have hd : 0 < δ := lt_min C.pos (by positivity)
  refine ⟨δ,hd,min_le_left _ _,Motion.of_compact_support ?_ (fun z => C.regular ?_)
    (C.finite δ)⟩
  · exact contDiff_id.sub ((contDiff_const (c := δ)).smul C.smooth_field)
  · apply (ContinuousLinearMap.opNorm_smul_le _ _).trans_lt
    rw [Real.norm_eq_abs,abs_of_pos hd]
    have hl := (hL z).trans (le_abs_self _)
    exact (mul_lt_mul_of_pos_left (show ‖fderiv ℝ C.field z‖ < |L|+1 by linarith) hd).trans_le
      ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))

theorem Cut.on_line (δ : ℝ) (x : E p) (hx : x ∈ B) (t : ℝ) (ht : t ∈ Icc (-1) 1) :
    C.shift δ (P.F (x,t)) = P.F (x,t - δ * C.b (P.F (x,t))) := by
  rw [shift,field,smul_smul,P.shift x hx t ht]

theorem Cut.iterate {δ : ℝ} (hd : 0 < δ) (he : δ ≤ C.ε)
    (x : E p) (hx : x ∈ B) (t : ℝ) (ht : t ∈ Icc 0 (P.h x)) (n : ℕ) :
    ∃ u ∈ Icc (-(2*C.ε)) (P.h x), (C.shift δ)^[n] (P.F (x,t)) = P.F (x,u) ∧
      (x ∈ P.missing U → 0 < u → u ≤ 1 - n*δ) := by
  induction n with
  | zero =>
    refine ⟨t,⟨by linarith [C.pos,ht.1],ht.2⟩,rfl,fun _ _ => ?_⟩
    simpa using ht.2.trans (P.bh x).2
  | succ n ih =>
    obtain ⟨u,hu,hu',h⟩ := ih
    have hr : u ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hu.1,C.le],hu.2.trans (P.bh x).2⟩
    have hb := C.bounds (P.F (x,u))
    have ha := mul_nonneg hd.le hb.1
    refine ⟨u - δ * C.b (P.F (x,u)),⟨?_,(sub_le_self _ ha).trans hu.2⟩,?_,?_⟩
    · rcases le_or_gt u (-C.ε) with h'|h'
      · rw [C.stop x hx _ ⟨hr.1,h'⟩,mul_zero,sub_zero]
        exact hu.1
      · linarith [mul_le_of_le_one_right hd.le hb.2]
    · rw [iterate_succ_apply',hu',C.on_line δ x hx u hr]
    · intro hm hp
      have hu₀ : 0 < u := hp.trans_le (sub_le_self _ ha)
      rw [C.one x hm _ ⟨hu₀.le,hu.2⟩,mul_one,Nat.cast_succ]
      linarith [h hm hu₀]

include C in
theorem Cut.motion : ∃ D : Motion 5, (∃ R : ℝ, ∀ z, R < ‖z‖ → D.map z = z) ∧
    (∀ z ∈ K, D.map z = z) ∧
    ∀ x ∈ B, ∀ t ∈ Icc 0 (P.h x), D.map (P.F (x,t)) ∈ U := by
  obtain ⟨δ,hd,he,D,hD⟩ := C.small
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨G,hG⟩ := Push.iterated D n
  rw [hD] at hG
  refine ⟨G,?_,?_,?_⟩
  · obtain ⟨R,hR⟩ := C.finite δ
    exact ⟨R,fun z hz => (congrFun hG z).trans (iterate_fixed (hR z hz) n)⟩
  · intro z hz
    refine (congrFun hG z).trans (iterate_fixed ?_ n)
    rw [shift,field,C.fixed z hz,zero_smul,smul_zero,sub_zero]
  · intro x hx t ht
    obtain ⟨u,hu,hu',h⟩ := C.iterate hd he x hx t ht n
    rw [congrFun hG,hu']
    rcases le_or_gt u 0 with hu₀|hu₀
    · exact C.below x hx u ⟨hu.1,hu₀⟩
    · by_contra h'
      have hle := h ⟨hx,u,⟨hu₀.le,hu.2⟩,h'⟩ hu₀
      linarith [(div_lt_iff₀ hd).mp hn]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [T2Space X]

theorem Family.push (P : Family B) (e A : Cell X) {L : Set X}
    (hL : IsCompact L) (hA : L ⊆ range A.map)
    (h0 : ∀ x ∈ B, e.map (P.F (x,0)) ∈ range A.map)
    (hc : ∀ x ∈ B, ∀ t ∈ Icc 0 (P.h x), e.map (P.F (x,t)) ∈ L →
      ∀ u ∈ Icc 0 (P.h x), e.map (P.F (x,u)) ∈ range A.map) :
    ∃ C' : Cell X, L ⊆ range C'.map ∧
      ∀ x ∈ B, ∀ t ∈ Icc 0 (P.h x), e.map (P.F (x,t)) ∈ range C'.map := by
  obtain ⟨C'⟩ := P.exists_cut (A.open_range.preimage e.continuous)
    (fun x hx => h0 x hx) (hL.isClosed.preimage e.continuous) (by
      rintro x ⟨hx,u,hu,he⟩ t ht hk
      exact he (hc x hx t ht hk u hu))
  obtain ⟨D,hD,hfixed,hm⟩ := C'.motion
  let T := e.transfer D hD
  have lift (x : X) (hx : T x ∈ range A.map) : x ∈ range (A.move T.symm).map := by
    obtain ⟨q,hq⟩ := hx
    exact ⟨q,(congrArg T.symm hq).trans (T.symm_apply_apply _)⟩
  refine ⟨A.move T.symm,fun x hx => lift x ?_,fun x hx t ht => lift _ ?_⟩
  · have he : T x = x := by
      change e.extend D.map x = x
      by_cases hr : x ∈ range e.map
      · obtain ⟨q,rfl⟩ := hr
        rw [e.extend_map,hfixed q hx]
      · exact e.extend_out _ hr
    rw [he]
    exact hA hx
  · change e.extend D.map (e.map _) ∈ _
    rw [e.extend_map]
    exact hm x hx t ht

end TwoLink.External.Engulf.Sweep
