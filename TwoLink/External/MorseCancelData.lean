module

public import TwoLink.External.MorseStage
public import TwoLink.External.MorsePassageProject
public import TwoLink.External.MorseOrderReflect

/-!
# Local cancellation data and reflection

A replacement through a closed interval of heights must be regular
throughout the interval and leave the complement unchanged. This suffices
to obtain another height of the same body with exactly the specified two
critical points removed, including after reflection.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  [IsManifold (𝓡 3) ∞ X] {f : X → ℝ} {a b : ℝ}

structure Replacement (f : X → ℝ) (a b : ℝ) where
  g : X → ℝ
  smooth : Smooth 3 g
  outside : ∀ z, f z ∉ Icc a b → g z = f z
  inside : ∀ z, f z ∈ Icc a b → g z ∈ Icc a b
  regular : ∀ z, f z ∈ Icc a b → ¬ Critical 3 g z

namespace Replacement

variable (R : Replacement f a b) {z : X}

omit [IsManifold (𝓡 3) ∞ X] in
lemma fixed (hf : Smooth 3 f) (hz : f z ∉ Icc a b) : R.g =ᶠ[𝓝 z] f :=
  (hf.continuous.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem hz)).mono
    (fun _ h => R.outside _ h)

lemma critical (hf : Smooth 3 f) : Critical 3 R.g z ↔ Critical 3 f z ∧ f z ∉ Icc a b := by
  by_cases h : f z ∈ Icc a b
  · exact iff_of_false (R.regular _ h) (fun hh => hh.2 h)
  rw [and_iff_left h]
  exact critical_congr hf R.smooth (c := 0) (by simp only [add_zero]; exact R.fixed hf h)

lemma mirror_mem {t : ℝ} : 1-t ∈ Icc a b ↔ t ∈ Icc (1-b) (1-a) := by
  simp only [mem_Icc]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

def unreflect (T : Replacement (reflect f) a b) : Replacement f (1-b) (1-a) where
  g := reflect T.g
  smooth := reflect_smooth T.smooth
  outside y hy := by
    rw [reflect,T.outside y (mt mirror_mem.mp hy),reflect,sub_sub_cancel]
  inside y hy := by
    exact (mirror_mem (a := a) (b := b) (t := 1-T.g y)).mp (by rw [sub_sub_cancel]; exact T.inside _ (mirror_mem.mpr hy))
  regular _ hy := mt (reflect_critical T.smooth).mp (T.regular _ (mirror_mem.mpr hy))

end Replacement

namespace Stage

variable (A : Stage f 0 3) (D : Stage f 1 2)

def Once {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
    (P : Passage A.B D.A L R) : Prop :=
  ∃! u : Sphere 0, P.e.symm (D.crossing.lower.tube.map (u,0)) ∈ range A.crossing.upper.sphereMap

def Cancel01 : Prop :=
  ∃ (L : EndShift 3 f (f A.x+A.d)) (R : EndShift 3 f (f D.x-D.d)),
    ∀ P : Passage A.B D.A L R, A.Once D P →
      Nonempty (Replacement f (f A.x-A.d) (f D.x+D.d))

end Stage
end TwoLink.External.Morse

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

variable {B : FibreBody} (H : B.Height) {a b : ℝ} (R : Replacement H.f a b)

include R in
theorem remove_pair_eq (ha : 0 < a) (hb : b < 1) {x y : B.X}
    (hx : H.f x ∈ Icc a b) (hy : H.f y ∈ Icc a b)
    (hu : ∀ z, H.f z ∈ Icc a b → Critical 3 H.f z → z = x ∨ z = y) :
    ∃ H' : B.Height, H'.f = R.g ∧ points 3 H'.f B.K = points 3 H.f B.K \ {x,y} ∧
      ∀ z ∈ points 3 H'.f B.K, H'.f =ᶠ[𝓝 z] H.f := by
  have hm (z : B.X) : R.g z ≤ 1 ↔ H.f z ≤ 1 := by
    by_cases hz : H.f z ∈ Icc a b
    · exact iff_of_true ((R.inside z hz).2.trans hb.le) (hz.2.trans hb.le)
    rw [R.outside _ hz]
  have hi (z : B.X) : R.g z < 1 ↔ H.f z < 1 := by
    by_cases hz : H.f z ∈ Icc a b
    · exact iff_of_true ((R.inside z hz).2.trans_lt hb) (hz.2.trans_lt hb)
    rw [R.outside _ hz]
  have he : points 3 R.g B.K = points 3 H.f B.K \ {x,y} := by
    ext z
    change z ∈ B.K ∧ Critical 3 R.g z ↔
      (z ∈ B.K ∧ Critical 3 H.f z) ∧ ¬ (z = x ∨ z = y)
    rw [R.critical H.smooth]
    constructor
    · rintro ⟨hz,hc,h⟩
      exact ⟨⟨hz,hc⟩,by rintro (rfl|rfl); exact h hx; exact h hy⟩
    exact fun h => ⟨h.1.1,h.1.2,fun ha' => h.2 (hu _ ha' h.1.2)⟩
  have hg (z : B.X) (hz : z ∈ points 3 R.g B.K) : R.g =ᶠ[𝓝 z] H.f :=
    R.fixed H.smooth ((R.critical H.smooth).mp hz.2).2
  have hsub : points 3 R.g B.K ⊆ points 3 H.f B.K := he.le.trans sdiff_subset
  refine ⟨⟨R.g,R.smooth,?_,fun z => (H.mem z).trans (hm z).symm,
    fun z => (H.interior z).trans (hi z).symm,?_,?_,H.finite.subset hsub,?_⟩,rfl,he,hg⟩
  · intro z
    by_cases hz : H.f z ∈ Icc a b
    · exact ha.trans_le (R.inside z hz).1
    rw [R.outside z hz]
    exact H.pos z
  · filter_upwards [H.rim,gt_mem_nhds (sub_pos.mpr hb)] with t ht h u
    rw [R.outside _ (fun hz => (show b < H.f (B.c (u,t)) by rw [ht]; linarith).not_ge hz.2),ht]
  · intro z hz
    exact (H.morse _ (hsub hz)).congr (c := 0) (by simp only [add_zero]; exact hg z hz)
  intro z hz w hw he'
  exact H.distinct (hsub hz) (hsub hw)
    ((hg z hz).self_of_nhds.symm.trans (he'.trans (hg w hw).self_of_nhds))

include R in
theorem remove_pair (ha : 0 < a) (hb : b < 1) {x y : B.X}
    (hx : H.f x ∈ Icc a b) (hy : H.f y ∈ Icc a b)
    (hu : ∀ z, H.f z ∈ Icc a b → Critical 3 H.f z → z = x ∨ z = y) :
    ∃ H' : B.Height, points 3 H'.f B.K = points 3 H.f B.K \ {x,y} ∧
      ∀ z ∈ points 3 H'.f B.K, H'.f =ᶠ[𝓝 z] H.f :=
  (H.remove_pair_eq R ha hb hx hy hu).imp fun _ h => h.2

end TwoLink.External.FibreBody.Height
