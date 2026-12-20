module

public import TwoLink.External.SingularLocalEuclid
public import TwoLink.External.ComplementDiscrete

/-!
# Orienting local generators and constructing a fundamental chain

The change between two integral generators is a unit. The relation between
fixed chains persists on a neighborhood by compactness of the error support.
Thus the signs form discrete transition functions. On a simply connected
space these can be trivialized, and compact gluing then produces one chain
realizing the chosen local orientation over every point of a compact set.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Local

open Set Filter External.Diag
open scoped Topology Classical

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  {K : Set X} {a b c : Chain n X}

namespace Generator

theorem congr (ha : Generator K a) (h : b-a ∈ Bdy n K) : Generator K b := by
  refine ⟨?_,?_,?_⟩
  · rw [← sub_add_cancel b a]
    exact (Cyc n _).add_mem (bdy_cyc h) ha.cyc
  · intro v hv
    obtain ⟨k,hk⟩ := ha.spans v hv
    refine ⟨k,?_⟩
    have e := (Bdy n _).sub_mem hk ((Bdy n K).zsmul_mem h k)
    rw [zsmul_sub] at e
    convert e using 1
    abel
  intro k hk
  apply ha.free
  have e := (Bdy n _).sub_mem hk ((Bdy n K).zsmul_mem h k)
  rwa [zsmul_sub,sub_sub_cancel] at e

theorem signed (ha : Generator K a) (u : ℤˣ) : Generator K ((u:ℤ) • a) := by
  refine ⟨(Cyc n K).zsmul_mem ha.cyc _,?_,?_⟩
  · intro v hv
    obtain ⟨k,hk⟩ := ha.spans v hv
    exact ⟨k * ↑u⁻¹,by rw [← mul_zsmul,mul_assoc,u.inv_mul,mul_one]; exact hk⟩
  intro k hk
  rw [← mul_zsmul] at hk
  exact (mul_eq_zero.mp (ha.free _ hk)).resolve_right u.ne_zero

lemma multiply {r s : ℤ} (h : b - r • a ∈ Bdy n K) (k : c - s • b ∈ Bdy n K) :
    c - (r*s) • a ∈ Bdy n K := by
  have e := (Bdy n K).add_mem k ((Bdy n K).zsmul_mem h s)
  rwa [zsmul_sub,sub_add_sub_cancel,← mul_zsmul,mul_comm s r] at e

theorem transition (ha : Generator K a) (hb : Generator K b) :
    ∃ u : ℤˣ, b - (u:ℤ) • a ∈ Bdy n K := by
  obtain ⟨r,hr⟩ := ha.spans _ hb.cyc
  obtain ⟨s,hs⟩ := hb.spans _ ha.cyc
  have h : r*s = 1 := ha.unique (multiply hr hs) (by rw [one_smul,sub_self]; exact zero_mem _)
  exact ⟨Units.mkOfMulEqOne r s h,hr⟩

end Generator

lemma cyc_of_points (h : ∀ x ∈ K, a ∈ Cyc n {x}) : a ∈ Cyc n K := by
  cases n with
  | zero => trivial
  | succ n =>
    apply mem_relative.mpr
    intro σ hσ x hx hk
    exact mem_relative.mp (h x hk) σ hσ hx (mem_singleton x)

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

theorem orient (U : X → Set X) (ho : ∀ i, IsOpen (U i)) (hi : ∀ i, i ∈ U i)
    (A : X → Chain n X) (ha : ∀ i, ∀ x ∈ U i, Generator {x} (A i)) :
    ∃ f : X → Chain n X, (∀ x, Generator {x} (f x)) ∧
      ∀ x, ∃ W ∈ 𝓝 x, Realizes W f := by
  have ht (i j x : X) : ∃ u : ℤˣ,
      x ∈ U i → x ∈ U j → A j - (u:ℤ) • A i ∈ Bdy n {x} := by
    by_cases h : x ∈ U i ∧ x ∈ U j
    · obtain ⟨u,hu⟩ := (ha i x h.1).transition (ha j x h.2)
      exact ⟨u,fun _ _ => hu⟩
    exact ⟨1,fun a b => (h ⟨a,b⟩).elim⟩
  choose g hg using ht
  have hcont (i j) : ContinuousOn (g i j) (U i ∩ U j) := by
    intro x hx
    obtain ⟨W,hw,hxw,h⟩ := bdy_neighborhood (hg i j x hx.1 hx.2)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := g i j x)).congr_of_eventuallyEq
    filter_upwards [((ho i).inter (ho j)).mem_nhds hx,
      hw.mem_nhds (hxw (mem_singleton x))] with y hy hwy
    exact Units.ext ((ha i y hy.1).unique (hg i j y hy.1 hy.2)
      (bdy_mono (singleton_subset_iff.mpr hwy) h))
  have hmul (i j k x : X) (u : x ∈ U i) (v : x ∈ U j) (w : x ∈ U k) :
      g i j x * g j k x = g i k x :=
    Units.ext ((ha i x u).unique (Generator.multiply (hg i j x u v) (hg j k x v w))
      (hg i k x u w))
  obtain ⟨b,hb,hg'⟩ := External.VK.discrete_trivial U ho (fun x => ⟨x,hi x⟩) g hcont hmul
  let f (x : X) := (b x x : ℤ) • A x
  refine ⟨f,fun x => (ha x x (hi x)).signed _,?_⟩
  intro x
  let W := U x ∩ b x ⁻¹' {b x x}
  have hw : W ∈ 𝓝 x := inter_mem ((ho x).mem_nhds (hi x))
    (((hb x).continuousAt ((ho x).mem_nhds (hi x))).preimage_mem_nhds
      ((isOpen_discrete _).mem_nhds (mem_singleton _)))
  refine ⟨W,hw,f x,cyc_of_points (fun y hy => ((ha x y hy.1).signed _).cyc),?_⟩
  intro y hy
  have e : g x y y * b y y = b x x := (hg' x y y hy.1 (hi y)).trans hy.2
  have h := (Bdy n {y}).neg_mem ((Bdy n {y}).zsmul_mem
    (hg x y y hy.1 (hi y)) (b y y : ℤ))
  rw [zsmul_sub,neg_sub,← mul_zsmul,mul_comm,← Units.val_mul,e] at h
  exact h

/-- A fundamental chain on an arbitrary compact subset of a simply
connected manifold of dimension at least two. -/
theorem fundamental (h : Modeled (n+2) (univ : Set X)) (hk : IsCompact K) :
    ∃ a : Chain (n+2) X, a ∈ Cyc (n+2) K ∧ ∀ x ∈ K, Generator {x} a := by
  choose U ho hi A hA using fun x : X => h.generators x (mem_univ x)
  obtain ⟨f,hf,hs⟩ := orient U ho hi A hA
  have hv (L : Set X) (_ : L ⊆ K) (hl : IsCompact L) : Cyc (n+2+1) L ≤ Bdy (n+2+1) L :=
    Modeled.upper (n := n+1) (fun x _ => h x (mem_univ x)) hl _ (Nat.lt_succ_self _)
  have hp : Realizes K f := by
    apply patch hk hv
    intro x _
    obtain ⟨W,hw,a,ha,he⟩ := hs x
    exact ⟨W,hw,a,cyc_mono inter_subset_right ha,fun y hy => he y hy.2⟩
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨a,ha,fun x hx => (hf x).congr (he x hx)⟩

end TwoLink.Singular.Local
