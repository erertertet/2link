module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Subpath
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Gluing group-valued transport along paths

Start with a value for every curve contained in one member of an open
cover. Assume the two routes around each small square give the same
value. Extend along the interval by subdivision. A grid subdivision of
the square then gives homotopy invariance for arbitrary paths.

The order of multiplication agrees with the fundamental group in Mathlib.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.VK

open scoped unitInterval
open Set.Icc (convexComb)

variable {X G ι : Type} [TopologicalSpace X] [Group G]

/-- A multiplicative assignment to paths, invariant under homotopy
relative to the endpoints. -/
structure Transport (X G : Type) [TopologicalSpace X] [Group G] where
  val : ∀ {x y : X}, Path x y → G
  refl : ∀ x, val (Path.refl x) = 1
  trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), val (p.trans q) = val q * val p
  homotopic : ∀ {x y : X} {p q : Path x y}, p.Homotopic q → val p = val q

def row (F : C(I × I,X)) (s : I) : C(I,X) :=
  ⟨fun t => F (s,t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

def col (F : C(I × I,X)) (t : I) : C(I,X) :=
  ⟨fun s => F (s,t), F.continuous.comp (continuous_id.prodMk continuous_const)⟩

def cut (p : C(I,X)) (a b : I) : C(I,X) :=
  ⟨fun t => p (convexComb a b t), p.continuous.comp (Set.Icc.continuous_convexComb a b)⟩

@[simp] theorem cut_zero_one (p : C(I,X)) : cut p 0 1 = p := by
  ext t
  simp [cut]

@[simp] theorem cut_self (p : C(I,X)) (a : I) :
    cut p a a = ContinuousMap.const I (p a) := by
  ext t
  simp [cut]

/-- Data on small curves. The value of a curve outside the cover members
is arbitrary. -/
structure LocalRule (U : ι → Set X) (G : Type) [Group G] where
  weight : C(I,X) → G
  unit : ∀ x, weight (ContinuousMap.const I x) = 1
  square : ∀ i (F : C(I × I,X)), Set.range F ⊆ U i →
    weight (row F 1) * weight (col F 0) = weight (col F 1) * weight (row F 0)

theorem convex_mem {s t : I} (h : s ≤ t) (u : I) : convexComb s t u ∈ Set.Icc s t := by
  rw [← Set.uIcc_of_le h, ← Path.range_subpathAux]
  exact ⟨u,rfl⟩

namespace LocalRule

variable {U : ι → Set X} (W : LocalRule U G)

theorem split {p : C(I,X)} {a b c : I} (hab : a ≤ b) (hbc : b ≤ c)
    (i : ι) (h : ∀ t ∈ Set.Icc a c, p t ∈ U i) :
    W.weight (cut p b c) * W.weight (cut p a b) = W.weight (cut p a c) := by
  let F : C(I × I,X) :=
    ⟨fun z => p (convexComb (convexComb a b z.1) c z.2),
      p.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
        (((Set.Icc.continuous_convexComb a b).comp continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd)))⟩
  have hs : Set.range F ⊆ U i := by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    have hs := convex_mem hab s
    have ht := convex_mem (hs.2.trans hbc) t
    exact h _ ⟨hs.1.trans ht.1,ht.2⟩
  have eq := W.square i F hs
  have h₁ : row F 1 = cut p b c := by ext t; simp [F,row,cut]
  have h₂ : col F 0 = cut p a b := by ext t; simp [F,col,cut]
  have h₃ : col F 1 = ContinuousMap.const I (p c) := by ext t; simp [F,col]
  have h₄ : row F 0 = cut p a c := by ext t; simp [F,row,cut]
  rwa [h₁,h₂,h₃,h₄,W.unit,one_mul] at eq

/-- A potential whose increments agree with the small-curve rule up to b. -/
def Valid (p : C(I,X)) (b : I) (f : I → G) : Prop :=
  ∀ i s t, s ≤ t → t ≤ b → (∀ r ∈ Set.Icc s t, p r ∈ U i) →
    f t = W.weight (cut p s t) * f s

theorem extend {p : C(I,X)} {a b : I} {f : I → G}
    (hf : W.Valid p a f) (i : ι) (hi : ∀ r ∈ Set.Icc a b, p r ∈ U i) :
    ∃ g, W.Valid p b g := by
  let g (t : I) := if t ≤ a then f t else W.weight (cut p a t) * f a
  have he {t : I} (ht : t ≤ a) : g t = f t := ite_eq_left ht
  have he' {t : I} (ht : a < t) : g t = W.weight (cut p a t) * f a := ite_eq_right ht.not_ge
  refine ⟨g, ?_⟩
  intro j s t hst htb hj
  rcases le_or_gt t a with ht | ht
  · rw [he ht,he (hst.trans ht)]
    exact hf j _ _ hst ht hj
  rw [he' ht]
  rcases le_or_gt s a with hs | hs
  · rw [he hs, hf j s a hs le_rfl (fun r hr => hj r ⟨hr.1,hr.2.trans ht.le⟩),
      ← mul_assoc, W.split hs ht.le j hj]
  rw [he' hs, ← mul_assoc, W.split hs.le hst i
    (fun r hr => hi r ⟨hr.1,hr.2.trans htb⟩)]

theorem exists_valid (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (p : C(I,X)) : ∃ f, W.Valid p 1 f := by
  obtain ⟨t,h₀,_,⟨n,hn⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => p ⁻¹' U i) (fun i => (ho i).preimage p.continuous)
    (fun z _ => Set.mem_iUnion.mpr (hc (p z)))
  have aux (k : ℕ) : ∃ f, W.Valid p (t k) f := by
    induction k with
    | zero =>
      rw [h₀]
      refine ⟨fun _ => 1, ?_⟩
      intro i a b hab hb _
      have he := le_antisymm hab (hb.trans (show (0 : I) ≤ a from a.property.1))
      rw [he,cut_self,W.unit,one_mul]
    | succ k ih =>
      obtain ⟨i,hi⟩ := hs k
      obtain ⟨f,hf⟩ := ih
      exact W.extend hf i (fun _ h => hi h)
  simpa only [hn n le_rfl] using aux n

variable (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)

def increment (p : C(I,X)) (a b : I) : G :=
  let f := Classical.choose (W.exists_valid ho hc p)
  f b * (f a)⁻¹

@[simp] theorem increment_self (p : C(I,X)) (s : I) : W.increment ho hc p s s = 1 := by
  simp [increment]

theorem increment_mul (p : C(I,X)) (s t u : I) :
    W.increment ho hc p t u * W.increment ho hc p s t = W.increment ho hc p s u := by
  simp [increment,mul_assoc]

theorem increment_small {p : C(I,X)} {a b : I} (h : a ≤ b) (i : ι)
    (hi : ∀ r ∈ Set.Icc a b, p r ∈ U i) :
    W.increment ho hc p a b = W.weight (cut p a b) := by
  rw [increment]
  dsimp only
  rw [Classical.choose_spec (W.exists_valid ho hc p) i a b h b.property.2 hi, mul_inv_cancel_right]

def across (F : C(I × I,X)) (a b c d : I) : Prop :=
  W.increment ho hc (row F b) c d * W.increment ho hc (col F c) a b =
    W.increment ho hc (col F d) a b * W.increment ho hc (row F a) c d

theorem across_small {F : C(I × I,X)} {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d)
    (i : ι) (hi : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, F (s,t) ∈ U i) :
    W.across ho hc F a b c d := by
  rw [across,
    W.increment_small ho hc hcd i (hi b ⟨hab,le_rfl⟩),
    W.increment_small ho hc hab i (fun s hs => hi s hs c ⟨le_rfl,hcd⟩),
    W.increment_small ho hc hab i (fun s hs => hi s hs d ⟨hcd,le_rfl⟩),
    W.increment_small ho hc hcd i (hi a ⟨le_rfl,hab⟩)]
  let H : C(I × I,X) := ⟨fun p => F (convexComb a b p.1, convexComb c d p.2),
    F.continuous.comp ((Set.Icc.continuous_convexComb a b).prodMap
      (Set.Icc.continuous_convexComb c d))⟩
  have h := W.square i H (Set.range_subset_iff.mpr fun p =>
    hi _ (convex_mem hab p.1) _ (convex_mem hcd p.2))
  have h₁ : row H 1 = cut (row F b) c d := by ext t; simp [H,row,cut]
  have h₂ : col H 0 = cut (col F c) a b := by ext t; simp [H,col,cut]
  have h₃ : col H 1 = cut (col F d) a b := by ext t; simp [H,col,cut]
  have h₄ : row H 0 = cut (row F a) c d := by ext t; simp [H,row,cut]
  rwa [h₁,h₂,h₃,h₄] at h

theorem across_h {F : C(I × I,X)} {a b c d e : I}
    (h : W.across ho hc F a b d e) (k : W.across ho hc F b c d e) :
    W.across ho hc F a c d e := by
  rw [across] at *
  rw [← W.increment_mul ho hc (col F d) a b c, ← mul_assoc, k,
    mul_assoc, h, ← mul_assoc, W.increment_mul]

theorem across_v {F : C(I × I,X)} {a b c d e : I}
    (h : W.across ho hc F a b c d) (k : W.across ho hc F a b d e) :
    W.across ho hc F a b c e := by
  rw [across] at *
  rw [← W.increment_mul ho hc (row F b) c d e, mul_assoc, h,
    ← mul_assoc, k, mul_assoc, W.increment_mul]

private theorem interval_induction {δ : ℝ} (hδ : 0 < δ) (P : I → I → Prop)
    (start : P 0 0) (step : ∀ a b c, P a b → P b c → P a c)
    (small : ∀ a b, a ≤ b → ∀ x, Set.Icc a b ⊆ Metric.ball x δ → P a b) :
    P 0 1 := by
  obtain ⟨t,h₀,hm,⟨n,hn⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : I => Metric.ball x δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hδ⟩)
  have aux (k : ℕ) : P 0 (t k) := by
    induction k with
    | zero => rwa [h₀]
    | succ k ih =>
      obtain ⟨x,hx⟩ := hs k
      exact step _ _ _ ih (small _ _ (hm (Nat.le_succ k)) x hx)
  simpa only [hn n le_rfl] using aux n

theorem across_all (F : C(I × I,X)) : W.across ho hc F 0 1 0 1 := by
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := fun i => F ⁻¹' U i) (fun i => (ho i).preimage F.continuous)
    (fun p _ => Set.mem_iUnion.mpr (hc (F p)))
  apply interval_induction hδ (fun a b => W.across ho hc F a b 0 1)
    (by simp [across]) (fun _ _ _ => W.across_h ho hc)
  intro a b hab x hx
  apply interval_induction hδ (fun c d => W.across ho hc F a b c d)
    (by simp [across]) (fun _ _ _ => W.across_v ho hc)
  intro c d hcd y hy
  obtain ⟨i,hi⟩ := hball (x,y) (Set.mem_univ _)
  apply W.across_small ho hc hab hcd i
  intro s hs t ht
  apply hi (a := (s,t))
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hx hs,hy ht⟩

theorem agree {p : C(I,X)} (i : ι) (hi : Set.range p ⊆ U i) :
    W.increment ho hc p 0 1 = W.weight p := by
  rw [W.increment_small ho hc (show (0:I) ≤ 1 from (1:I).property.1) i
    (fun t _ => hi ⟨t,rfl⟩), cut_zero_one]

def extended : LocalRule (fun _ : Unit => (Set.univ : Set X)) G where
  weight p := W.increment ho hc p 0 1
  unit x := by
    obtain ⟨i,hi⟩ := hc x
    rw [W.agree ho hc i (Set.range_subset_iff.mpr fun _ => hi),W.unit]
  square _ F _ := W.across_all ho hc F

end LocalRule

private theorem trans_left {x y z : X} (p : Path x y) (q : Path y z) :
    cut (p.trans q).toContinuousMap 0 unitInterval.half = p.toContinuousMap := by
  ext t
  change (p.trans q) (convexComb 0 unitInterval.half t) = p t
  have h : (convexComb 0 unitInterval.half t : ℝ) ≤ 1/2 :=
    (convex_mem (show (0:I) ≤ unitInterval.half from unitInterval.half.property.1) t).2
  rw [Path.trans_apply, dite_eq_left h]
  apply congrArg p
  ext
  simp only [Set.Icc.coe_convexComb,unitInterval.coe_half,show ((0:I):ℝ)=0 from rfl]
  ring

private theorem trans_right {x y z : X} (p : Path x y) (q : Path y z) :
    cut (p.trans q).toContinuousMap unitInterval.half 1 = q.toContinuousMap := by
  ext t
  change (p.trans q) (convexComb unitInterval.half 1 t) = q t
  rw [Path.trans_apply]
  split
  next h =>
    have ht : t = 0 := by
      apply Subtype.ext
      change (t:ℝ) = 0
      have h' := h
      simp only [Set.Icc.coe_convexComb,unitInterval.coe_half,show ((1:I):ℝ)=1 from rfl] at h'
      linarith [t.property.1]
    subst t
    refine Eq.trans ?_ (p.target.trans q.source.symm)
    apply congrArg p
    ext
    simp only [Set.Icc.convexComb_zero,unitInterval.coe_half,show ((1:I):ℝ)=1 from rfl]
    norm_num
  next =>
    apply congrArg q
    ext
    simp only [Set.Icc.coe_convexComb,unitInterval.coe_half,show ((1:I):ℝ)=1 from rfl]
    ring

namespace LocalRule

variable {U : ι → Set X} (W : LocalRule U G)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)

def transport : Transport X G where
  val p := (W.extended ho hc).weight p.toContinuousMap
  refl := (W.extended ho hc).unit
  trans p q := by
    have h := (W.extended ho hc).split (p := (p.trans q).toContinuousMap)
      (show (0:I) ≤ unitInterval.half from unitInterval.half.property.1)
      (show unitInterval.half ≤ (1:I) from unitInterval.half.property.2)
      () (fun _ _ => Set.mem_univ _)
    rw [trans_left,trans_right,cut_zero_one] at h
    exact h.symm
  homotopic := by
    rintro x y p q ⟨H⟩
    let F := H.toHomotopy.toContinuousMap
    have h := (W.extended ho hc).square () F (Set.subset_univ _)
    have h₁ : row F 1 = q.toContinuousMap := ContinuousMap.ext H.toHomotopy.apply_one
    have h₂ : col F 0 = ContinuousMap.const I x := ContinuousMap.ext H.source
    have h₃ : col F 1 = ContinuousMap.const I y := ContinuousMap.ext H.target
    have h₄ : row F 0 = p.toContinuousMap := ContinuousMap.ext H.toHomotopy.apply_zero
    rw [h₁,h₂,h₃,h₄, (W.extended ho hc).unit, (W.extended ho hc).unit,mul_one,one_mul] at h
    exact h.symm

theorem transport_eq (i : ι) {x y : X} (p : Path x y) (hp : Set.range p ⊆ U i) :
    (W.transport ho hc).val p = W.weight p.toContinuousMap := W.agree ho hc i hp

end LocalRule

theorem transport_of_local (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (f : X → X → G)
    (hf : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, ∀ c ∈ U i, f b c * f a b = f a c) :
    ∃ T : Transport X G,
      ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i → T.val p = f x y := by
  let W : LocalRule U G := {
    weight := fun p => f (p 0) (p 1)
    unit := by
      intro x
      obtain ⟨i,h⟩ := hc x
      apply mul_left_cancel (a := f x x)
      rw [mul_one]
      exact hf i x h x h x h
    square := by
      intro i F h
      exact (hf i _ (h ⟨(0,0),rfl⟩) _ (h ⟨(1,0),rfl⟩) _ (h ⟨(1,1),rfl⟩)).trans
        (hf i _ (h ⟨(0,0),rfl⟩) _ (h ⟨(0,1),rfl⟩) _ (h ⟨(1,1),rfl⟩)).symm }
  refine ⟨W.transport ho hc, ?_⟩
  intro i x y p hp
  rw [W.transport_eq ho hc i p hp]
  exact congrArg₂ f p.source p.target

end TwoLink.External.VK
