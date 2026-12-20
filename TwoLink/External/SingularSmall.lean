module

public import TwoLink.External.SingularMesh
public import TwoLink.External.SingularClasses

/-!
# Small chains for arbitrary open covers

For any open cover every positive-dimensional homology class admits a
representative subordinate to the cover. Every subordinate boundary
has a subordinate filling. Both statements refer to the concrete chains
and the original singular homology groups.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Convexity Filter

variable {X I : Type} [TopologicalSpace X] {n m : ℕ}
  {U : I → Set X} {c b : Chain n X}

def Small (U : I → Set X) (c : Chain n X) : Prop :=
  On (fun σ => ∃ i, Set.range σ ⊆ U i) c

namespace Small

lemma zero : Small U (0 : Chain n X) := On.zero

lemma add (hc : Small U c) (hb : Small U b) : Small U (c+b) := On.add hc hb

lemma sub (hc : Small U c) (hb : Small U b) : Small U (c-b) := On.sub hc hb

lemma smul (hc : Small U c) (k : ℤ) : Small U (k • c) := On.smul hc k

lemma act (hc : Small U c) (u : Chain m (Delta n)) : Small U (Singular.act u c) := by
  apply On.map
  intro σ hσ
  obtain ⟨i,hi⟩ := hc _ hσ
  rw [act_single]
  exact On.push_of _ fun _ _ => ⟨i,fun _ e => by
    obtain ⟨x,rfl⟩ := e
    exact hi (Set.mem_range_self _)⟩

lemma sd (hc : Small U c) : Small U (Singular.sd n c) := hc.act _

lemma homotopy (hc : Small U c) : Small U (Singular.homotopy n c) := hc.act _

lemma iter (hc : Small U c) (t : ℕ) : Small U (Singular.iter n t c) := by
  induction t with
  | zero => exact hc
  | succ t ih => exact ih.sd

lemma boundary {c : Chain (n+1) X} (hc : Small U c) : Small U (d n c) := by
  apply On.map
  intro σ hσ
  obtain ⟨i,hi⟩ := hc _ hσ
  rw [d_single]
  apply On.sum
  intro j _
  apply On.smul
  refine On.single_of ⟨i,?_⟩
  rintro _ ⟨x,rfl⟩
  exact hi ⟨incl j x,rfl⟩

end Small

lemma eventually_small_single (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (σ : Simplex n X) : ∀ᶠ t in atTop, Small U (iter n t (single σ)) := by
  let e : Delta n → Fin (n+1) → ℝ := fun x => x.weights
  have he : Topology.IsEmbedding e := StdSimplex.isEmbedding_toFun_comp_weights _ _
  choose W hw hs using fun i => he.isInducing.isOpen_iff.mp ((ho i).preimage σ.continuous)
  have hd : Set.range e ⊆ ⋃ i, W i := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := hc (σ x)
    exact Set.mem_iUnion.mpr ⟨i,show x ∈ e ⁻¹' W i by rw [hs]; exact hi⟩
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range he.continuous) hw hd
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one hδ (ratio_lt_one n)
  filter_upwards [eventually_ge_atTop a] with t ht
  have hlt := lt_of_le_of_lt (pow_le_pow_of_le_one (ratio_nonneg n) (ratio_lt_one n).le ht) ha
  rw [iter_single]
  apply On.push_of
  intro f hf
  have hm := (iter_mesh n t _ hf).2
  obtain ⟨i,hi⟩ := h (e (f (center n))) (Set.mem_range_self _)
  refine ⟨i,?_⟩
  rintro _ ⟨x,rfl⟩
  change f x ∈ σ ⁻¹' U i
  rw [← hs i]
  apply hi
  rw [Metric.mem_ball,dist_pi_lt_iff hδ]
  intro j
  rw [Real.dist_eq,abs_lt,neg_lt,neg_sub]
  exact ⟨lt_of_le_of_lt (hm _ _ _) hlt,lt_of_le_of_lt (hm _ _ _) hlt⟩

theorem eventually_small (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (c : Chain n X) : ∀ᶠ t in atTop, Small U (iter n t c) := by
  have h : ∀ᶠ t in atTop, ∀ σ ∈ c.support, Small U (iter n t (single σ)) :=
    c.support.eventually_all.mpr fun σ _ => eventually_small_single ho hc σ
  exact h.mono fun t ht => On.map _ ht

lemma iter_class (x : Cycles n X) (t : ℕ) :
    ∃ y : Cycles n X, y.val = iter (n+1) t x.val ∧ classOf n y = classOf n x := by
  induction t with
  | zero => exact ⟨x,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨y,hy,he⟩ := ih
    have h : d n (sd (n+1) y.val) = 0 := by rw [d_sd,cycle_d,map_zero]
    refine ⟨⟨_,h⟩,by rw [iter_succ,← hy],Eq.trans ?_ he⟩
    symm
    exact (class_eq_iff _ _).mpr ⟨homotopy (n+1) y.val,by
      rw [d_homotopy,cycle_d,map_zero,sub_zero]⟩

theorem small_representative (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (z : Ambient.H (n+1) X) : ∃ x : Cycles n X, Small U x.val ∧ classOf n x = z := by
  obtain ⟨x,rfl⟩ := classOf_surjective n z
  obtain ⟨t,ht⟩ := (eventually_small ho hc x.val).exists
  obtain ⟨y,hy,he⟩ := iter_class x t
  exact ⟨y,hy.symm ▸ ht,he⟩

lemma iter_correction (z : Chain (n+1) X) (h : Small U (d n z)) (t : ℕ) :
    ∃ c : Chain (n+1) X, Small U c ∧ d n c = d n z - d n (iter (n+1) t z) := by
  induction t with
  | zero => exact ⟨0,Small.zero,by rw [iter_zero,sub_self,map_zero]⟩
  | succ t ih =>
    obtain ⟨c,hc,he⟩ := ih
    let a := iter (n+1) t z
    have ha : Small U (d n a) := by unfold a; rw [d_iter]; exact h.iter _
    have eq : d n (homotopy n (d n a)) = d n a - d n (sd (n+1) a) := by
      have k := d_d (homotopy (n+1) a)
      rw [d_homotopy,map_sub,map_sub,sub_eq_zero] at k
      exact k.symm
    refine ⟨c + homotopy n (d n a),hc.add ha.homotopy,?_⟩
    rw [map_add,he,eq,iter_succ]
    exact sub_add_sub_cancel _ _ _

theorem small_filling (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (z : Chain (n+1) X) (h : Small U (d n z)) :
    ∃ b : Chain (n+1) X, Small U b ∧ d n b = d n z := by
  obtain ⟨t,ht⟩ := (eventually_small ho hc z).exists
  obtain ⟨b,hb,he⟩ := iter_correction z h t
  exact ⟨b+iter (n+1) t z,hb.add ht,by rw [map_add,he,sub_add_cancel]⟩

end TwoLink.Singular
