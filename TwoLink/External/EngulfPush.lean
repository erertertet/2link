module

public import TwoLink.External.EngulfPushCutoff
public import TwoLink.External.EngulfMotion

/-!
# Engulfing a family of parallel segments

Use a sufficiently small downward displacement with smooth cutoff.
Its derivative differs from the identity by an operator of norm less
than one, so it is a compactly supported diffeomorphism. Iterate a
uniform number of times. Each segment that needed moving ends inside
a thin collar of its base, while the protected set is fixed pointwise.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Metric Function Polar
open scoped ContDiff

namespace Push

variable {U B F : Set (E 5)} {v : E 5} (C : Cut v U B F)

def Cut.field (z : E 5) := C.b z • v

def Cut.shift (δ : ℝ) (z : E 5) := z - δ • C.field z

theorem Cut.smooth_field : ContDiff ℝ ∞ C.field := C.smooth.smul contDiff_const

theorem Cut.compact_field : HasCompactSupport C.field :=
  C.compact.smul_right (f' := fun _ => v)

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

theorem Cut.on_line (δ : ℝ) (x : E 5) (t : ℝ) :
    C.shift δ (x + t • v) = x + (t - δ * C.b (x + t • v)) • v := by
  rw [shift,field,smul_smul,sub_smul,← add_sub_assoc]

theorem Cut.iterate {δ : ℝ} (hd : 0 < δ) (he : δ ≤ C.ε)
    (x : E 5) (hx : x ∈ B) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ u ∈ Icc (-(2*C.ε)) 1, (C.shift δ)^[n] (x+t • v) = x+u • v ∧
      (x ∈ missing v U B → 0 < u → u ≤ 1 - n*δ) := by
  induction n with
  | zero =>
    refine ⟨t,⟨by linarith [C.pos,ht.1],ht.2⟩,rfl,fun _ _ => ?_⟩
    simpa using ht.2
  | succ n ih =>
    obtain ⟨u,hu,hu',h⟩ := ih
    have hb := C.bounds (x+u • v)
    have ha := mul_nonneg hd.le hb.1
    refine ⟨u - δ * C.b (x+u • v),⟨?_,(sub_le_self _ ha).trans hu.2⟩,?_,?_⟩
    · rcases le_or_gt u (-C.ε) with h'|h'
      · rw [C.stop x hx _ h',mul_zero,sub_zero]
        exact hu.1
      · linarith [mul_le_of_le_one_right hd.le hb.2]
    · rw [iterate_succ_apply',hu',C.on_line]
    · intro hm hp
      have hu₀ : 0 < u := hp.trans_le (sub_le_self _ ha)
      rw [C.one x hm _ ⟨hu₀.le,hu.2⟩,mul_one,Nat.cast_succ]
      linarith [h hm hu₀]

theorem iterated (D : Motion 5) (n : ℕ) :
    ∃ E' : Motion 5, (E'.map : E 5 → E 5) = (D.map : E 5 → E 5)^[n] := by
  induction n with
  | zero => exact ⟨Motion.identity,rfl⟩
  | succ n ih =>
    obtain ⟨E',he⟩ := ih
    refine ⟨E'.trans D,funext fun z => ?_⟩
    rw [iterate_succ_apply',← he]
    rfl

include C in
theorem Cut.motion : ∃ D : Motion 5, (∃ R : ℝ, ∀ z, R < ‖z‖ → D.map z = z) ∧
    (∀ z ∈ F, D.map z = z) ∧
    ∀ x ∈ B, ∀ t ∈ Icc (0:ℝ) 1, D.map (x + t • v) ∈ U := by
  obtain ⟨δ,hd,he,D,hD⟩ := C.small
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨G,hG⟩ := iterated D n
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

end Push

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [T2Space X]

/-- Enlarge a cell over parallel segments, protecting a compact subset of
the old cell. Any segment meeting that subset must already be covered. -/
theorem push (e A : Cell X) {K : Set X} {B : Set (E 5)}
    (v : E 5) (s : E 5 →L[ℝ] ℝ) (hv : s v = 1)
    (hB : IsCompact B) (hb : ∀ x ∈ B, s x = 0)
    (hK : IsCompact K) (hA : K ⊆ range A.map)
    (h0 : ∀ x ∈ B, e.map x ∈ range A.map)
    (hc : ∀ x ∈ B, ∀ t ∈ Icc (0:ℝ) 1, e.map (x+t • v) ∈ K →
      ∀ u ∈ Icc (0:ℝ) 1, e.map (x+u • v) ∈ range A.map) :
    ∃ C : Cell X, K ⊆ range C.map ∧
      ∀ x ∈ B, ∀ t ∈ Icc (0:ℝ) 1, e.map (x+t • v) ∈ range C.map := by
  obtain ⟨C⟩ := Push.exists_cut v s hv hB hb (A.open_range.preimage e.continuous)
    (fun x hx => h0 x hx) (hK.isClosed.preimage e.continuous) (by
      rintro x ⟨hx,u,hu,he⟩ t ht hk
      exact he (hc x hx t ht hk u hu))
  obtain ⟨D,hD,hfixed,hm⟩ := C.motion
  let T := e.transfer D hD
  have lift (x : X) (hx : T x ∈ range A.map) : x ∈ range (A.move T.symm).map := by
    obtain ⟨p,hp⟩ := hx
    exact ⟨p,(congrArg T.symm hp).trans (T.symm_apply_apply _)⟩
  refine ⟨A.move T.symm,fun x hx => lift x ?_,fun x hx t ht => lift _ ?_⟩
  · have he : T x = x := by
      change e.extend D.map x = x
      by_cases hr : x ∈ range e.map
      · obtain ⟨p,rfl⟩ := hr
        rw [e.extend_map,hfixed p hx]
      · exact e.extend_out _ hr
    rw [he]
    exact hA hx
  · change e.extend D.map (e.map _) ∈ _
    rw [e.extend_map]
    exact hm x hx t ht

end TwoLink.External.Engulf
