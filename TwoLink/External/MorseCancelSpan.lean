module

public import TwoLink.External.MorseCancelWindow
public import TwoLink.External.MorseOrderDrop

/-!
# Two profiles for cancellation across a regular band

The tip lies in the middle of the band. The upper profile lies
above the tip and above the original height. Construct it by
reflecting a scalar drop with derivative strictly less than one.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Cancellation

open scoped ContDiff Topology
open Set Filter Function

structure Span (α d β e : ℝ) extends Window (α-d) (α+d) (β-e) (β+e)

namespace Span

variable {α d β e s t z : ℝ} (S : Span α d β e)

theorem make (hd : 0 < d) (he : 0 < e) (hab : α+d < β-e) :
    Nonempty (Span α d β e) := by
  obtain ⟨W⟩ := Window.make (show α-d < α+d by linarith)
    hab (show β-e < β+e by linarith)
  exact ⟨⟨W⟩⟩

include S in
lemma d_pos : 0 < d := by linarith [S.ua]

include S in
lemma e_pos : 0 < e := by linarith [S.bv]

lemma mirror_p (S' : Span (1-β) e (1-α) d) : S'.p = S.p := by linarith [S.gap,S'.gap]

def tip (s : ℝ) := S.lowAxis s + S.p

lemma tip_range (h : z^2 ≤ 4*((β+e)-(α-d))) :
    S.tip z ∈ Icc (α+d+6*S.p) (α+d+8*S.p) := by
  obtain ⟨hl,hu⟩ := S.low_bound h
  unfold tip
  constructor <;> linarith

lemma tip_smooth : ContDiff ℝ ∞ S.tip := S.low_smooth.add contDiff_const

lemma tip_deriv (s : ℝ) : HasDerivAt S.tip (-S.k) s := (S.low_deriv s).add_const _

def drop : Drop S.p (2*S.p) ((β-e)-(α-d)) :=
  (Drop.exists_drop (by linarith [S.pos]) (by linarith [S.pos,S.gap,S.ua])).some

def hill (t : ℝ) := t + S.drop.D ((β-e)-t)

lemma hill_smooth : ContDiff ℝ ∞ S.hill :=
  contDiff_id.add (S.drop.smooth.comp (contDiff_const.sub contDiff_id))

lemma hill_far : ∀ᶠ t in 𝓝 (β-e), S.hill t = t := by
  filter_upwards [lt_mem_nhds (show β-e-S.p < β-e by linarith [S.pos])] with t ht
  rw [hill,S.drop.low _ (by linarith),add_zero]

lemma hill_slope (t : ℝ) : ∃ s > 0, HasDerivAt S.hill s t := by
  let r := (β-e)-t
  have h : HasDerivAt S.drop.D (deriv S.drop.D r) r :=
    (S.drop.smooth.differentiable (by simp) r).hasDerivAt
  refine ⟨1+deriv S.drop.D r * (-1),by linarith [(S.drop.bound r).2],?_⟩
  exact (hasDerivAt_id' t).add (h.comp t ((hasDerivAt_id' t).const_sub _))

lemma hill_deriv (_ht : t ∈ Icc (α-d) (β-e)) : ∃ s > 0, HasDerivAt S.hill s t :=
  S.hill_slope _

lemma hill_mono : StrictMono S.hill := by
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨s,hs,h⟩ := S.hill_slope t
  rwa [h.deriv]

lemma hill_above (_ht : t ∈ Icc (α-d) (β-e)) : t ≤ S.hill t :=
  le_add_of_nonneg_right (S.drop.nonneg _)

lemma hill_range (ht : t ∈ Icc (α-d) (β-e)) :
    S.hill t ∈ Icc (α+d+8*S.p) (β-e) := by
  have he : α+d+8*S.p ≤ S.hill (α-d) := by
    rw [hill,S.drop.high.self_of_nhds]
    linarith [S.gap,S.pos]
  exact ⟨he.trans (S.hill_mono.monotone ht.1),
    (S.hill_mono.monotone ht.2).trans_eq S.hill_far.self_of_nhds⟩

end Span

end TwoLink.External.Morse.Cancellation
