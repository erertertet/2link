module

public import TwoLink.External.MorseFlowCollarTime
public import TwoLink.External.MorseFlowCollarModel

/-!
# Regular-band coordinates with prescribed germs at the ends

The main translation has constant time near each end. One additional
short shift supplies the remaining height difference, so the formulas
in the two given coordinate systems hold exactly near the end levels.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  {f : X → ℝ} {a b : ℝ}

structure Collared (A : EndShift n f a) (B : EndShift n f b) where
  go : X × ℝ → X
  back : X × ℝ → X
  forward : ∀ x, f x = a → ∀ t ∈ Icc 0 (b-a), Valid n f 1 go back (x,t)
  reverse : ∀ x, ∀ t ∈ Icc 0 (b-a), f x = a+t → Valid n f (-1) back go (x,t)
  start : ∀ x, f x = a → ∀ᶠ q in 𝓝 (x,(0:ℝ)), f q.1 = a → go q = A.lift.go q
  finish : ∀ x, f x = a → ∀ᶠ q in 𝓝 (x,b-a), f q.1 = a →
    go q = B.lift.go (go (q.1,b-a),q.2-(b-a))

namespace Collared

variable {A : EndShift n f a} {B : EndShift n f b}
  (T : Trivialization n f a b) (P : Step n f (f ⁻¹' Icc a b))
  (w : Schedule (b-a) P.radius) {x : X} {t : ℝ}

lemma forward_step (h : a < b) (hx : f x = a) (ht : t ∈ Icc 0 (b-a)) :
    Valid n f 1 (seqShift T.go P.go w.main (id-w.main))
      (seqShift P.back T.back (id-w.main) w.main) (x,t) := by
  have hx' : f x ∈ Icc a b := hx.symm ▸ left_mem_Icc.mpr h.le
  have hs : f x + w.main t ∈ Icc a b := by
    constructor <;> linarith [(w.range ht).1,(w.range ht).2]
  apply Valid.seq w.smooth (contDiff_id.sub w.smooth) (fun t => add_sub_cancel _ _)
    (T.forward x hx' _ hs)
  exact P.forward _ (by rw [mem_preimage,T.go_height hx' hs]; exact hs) _ (w.small _ ht)

lemma reverse_step (h : a < b) (ht : t ∈ Icc 0 (b-a)) (hx : f x = a+t) :
    Valid n f (-1) (seqShift P.back T.back (id-w.main) w.main)
      (seqShift T.go P.go w.main (id-w.main)) (x,t) := by
  have hx' : f x ∈ Icc a b := by constructor <;> linarith [ht.1,ht.2]
  have hu := P.reverse x hx' (t-w.main t) (w.small _ ht)
  have hm : f (P.back (x,t-w.main t)) = a+w.main t := by
    rw [hu.height]
    simp only [hx]
    ring
  apply Valid.seq (contDiff_id.sub w.smooth) w.smooth (fun t => sub_add_cancel _ _) hu
  apply T.reverse
  · change f (P.back (x,t-w.main t)) ∈ Icc a b
    constructor <;> linarith [(w.range ht).1,(w.range ht).2]
  change f (P.back (x,t-w.main t)) - w.main t ∈ Icc a b
  rw [hm,add_sub_cancel_right]
  exact left_mem_Icc.mpr h.le

include T w in
theorem of_schedule (h : a < b)
    (ha : ∀ x, f x = a → P.go =ᶠ[𝓝 (x,(0:ℝ))] A.lift.go)
    (hb : ∀ x, f x = b → P.go =ᶠ[𝓝 (x,(0:ℝ))] B.lift.go) :
    Nonempty (Collared A B) := by
  let G := seqShift T.go P.go w.main (id-w.main)
  have mem (x : X) (hx : f x = a) : f x ∈ Icc a b := hx.symm ▸ left_mem_Icc.mpr h.le
  have endmem (x : X) (hx : f x = a) : f x + (b-a) ∈ Icc a b := by
    rw [hx,add_sub_cancel]
    exact right_mem_Icc.mpr h.le
  have top (x : X) (hx : f x = a) : f (T.go (x,b-a)) = b := by
    rw [T.go_height (mem _ hx) (endmem _ hx),hx,add_sub_cancel]
  have hg (x : X) (hx : f x = a) : G (x,b-a) = T.go (x,b-a) := by
    change P.go (T.go (x,w.main (b-a)),(b-a)-w.main (b-a)) = _
    rw [w.high.self_of_nhds,sub_self]
    exact P.center _ (by rw [mem_preimage,top _ hx]; exact right_mem_Icc.mpr h.le)
  refine ⟨⟨G,seqShift P.back T.back (id-w.main) w.main,
    fun _ hx _ ht => forward_step T P w h hx ht,
    fun _ _ ht hx => reverse_step T P w h ht hx,?_,?_⟩⟩
  · intro x hx
    filter_upwards [ha x hx,continuousAt_snd.eventually w.low] with q hq hw he
    change P.go (T.go (q.1,w.main q.2),q.2-w.main q.2) = _
    rw [hw,T.center _ (mem _ he),sub_zero]
    exact hq
  intro x hx
  let u (q : X × ℝ) := (T.go (q.1,b-a),q.2-(b-a))
  have hu : Tendsto u (𝓝 (x,b-a)) (𝓝 (T.go (x,b-a),0)) := by
    have hs : ContinuousAt u (x,b-a) :=
      ((T.go_smooth (mem x hx) (endmem x hx)).continuousAt.comp
        (f := fun z => (z.1,b-a)) (continuousAt_fst.prodMk continuousAt_const)).prodMk
        (continuousAt_snd.sub continuousAt_const)
    simpa only [u,sub_self] using hs.tendsto
  filter_upwards [hu.eventually (hb _ (top x hx)),continuousAt_snd.eventually w.high]
    with q hq hw he
  change P.go (T.go (q.1,w.main q.2),q.2-w.main q.2) = B.lift.go (G (q.1,b-a),_)
  rw [hw,hg _ he]
  exact hq

end Collared

variable [IsManifold (𝓡 n) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem collared_band (A : EndShift n f a) (B : EndShift n f b)
    (hf : Smooth n f) (h : a < b) (hk : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ x, f x ∈ Icc a b → ¬ Critical n f x) : Nonempty (Collared A B) := by
  obtain ⟨P,ha,hb⟩ := A.step B hf h hk hr
  obtain ⟨T⟩ := regular_band hf hk hr
  obtain ⟨w⟩ := schedule (sub_pos.mpr h) P.pos
  exact Collared.of_schedule T P w h ha hb

end TwoLink.External.Morse
