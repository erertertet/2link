module

public import TwoLink.External.CrossForm

/-!
# Parallel spheres in a tube

A path of normal points sweeps out a chain with prescribed end spheres.
The path can avoid a prescribed second normal point, or can stay inside
the unit ball. A compact chain disjoint from the core also misses a
sufficiently close parallel sphere.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cross

open Set Topology Cut Local Product External.Diag Filter
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]
  {t : C(S × Cut.E,X)} {z : Chain 2 S} {A : Set Cut.E}
  {u v : Cut.E}

def strip (t : C(S × Cut.E,X)) (A : Set Cut.E) := t '' (univ ×ˢ A)

def level (t : C(S × Cut.E,X)) (z : Chain 2 S) (u : Cut.E) :=
  push 2 (t.comp (horizontal u)) z

def normal {n : ℕ} (t : C(S × Cut.E,X)) (a : S) (D : Chain n Cut.E) :=
  push n (t.comp (vertical a)) D

lemma strip_disjoint (ht : Function.Injective t) {A B : Set Cut.E} (h : Disjoint A B) :
    Disjoint (strip t A) (strip t B) :=
  disjoint_image_of_injective ht (Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp h hx.2 hy.2)

lemma level_inside (t : C(S × Cut.E,X)) (z : Chain 2 S) (u : Cut.E) :
    Inside (strip t {u}) (level t z u) := by
  apply (push_inside _ _).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,u),⟨mem_univ _,rfl⟩,rfl⟩

lemma rim_inside (t : C(S × Cut.E,X)) (a : S) (z : Chain 2 S) :
    Inside (strip t (Metric.sphere 0 1)) (normal t a (push 2 unitSphere z)) := by
  rw [normal,← push_comp]
  apply (push_inside _ _).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨(a,x.val),⟨mem_univ _,x.property⟩,rfl⟩

lemma sweep (t : C(S × Cut.E,X)) (hz : d 1 z = 0) (h : JoinedIn A u v) :
    ∃ w : Chain 3 X, d 2 w = level t z v - level t z u ∧ Inside (strip t A) w := by
  let H : C(I × S,X) := ⟨fun p => t (p.2,h.somePath p.1),
    t.continuous.comp (continuous_snd.prodMk (h.somePath.continuous.comp continuous_fst))⟩
  have hs : H.comp (vertical (0:I)) = t.comp (horizontal u) :=
    ContinuousMap.ext fun x => congrArg t (Prod.ext rfl h.somePath.source)
  have he : H.comp (vertical (1:I)) = t.comp (horizontal v) :=
    ContinuousMap.ext fun x => congrArg t (Prod.ext rfl h.somePath.target)
  refine ⟨push 3 H (p12.op.mul (single interval) z),?_,?_⟩
  · rw [d_push,p12.rule,hz,map_zero,smul_zero,add_zero,ends,map_sub,
      ← push_comp,← push_comp,he,hs]
    rfl
  · apply (push_inside _ _).mono
    rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨mem_univ p.2,h.somePath_mem p.1⟩,rfl⟩

lemma no_sphere {u : Cut.E} (hu : u ∈ Metric.ball (0 : Cut.E) 1) (b : S) : b.val ≠ u := by
  intro h
  have hs : u ∈ Metric.sphere (0 : Cut.E) 1 := h ▸ b.property
  exact (Metric.mem_ball.mp hu).ne (Metric.mem_sphere.mp hs)

lemma avoid (t : C(S × Cut.E,X)) (hz : d 1 z = 0) (b : S)
    (hu : u ∈ Metric.ball 0 1) (hv : v ≠ u) :
    ∃ w : Chain 3 X, d 2 w = level t z v - level t z b.val ∧
      Inside (strip t {u}ᶜ) w := by
  have hr : 1 < Module.rank ℝ Cut.E := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_cast
  exact sweep t hz ((isPathConnected_compl_singleton_of_one_lt_rank hr u).joinedIn
    b.val (no_sphere hu b) v hv)

lemma near [T2Space X] {C : Chain 3 X} (hc : Inside (range (core t))ᶜ C) :
    ∃ v ∈ Metric.ball (0 : Cut.E) 1, v ≠ 0 ∧ Inside (strip t {v})ᶜ C := by
  obtain ⟨K,hk,hs,hi⟩ := compact_support hc
  have h : (univ : Set S) ×ˢ ({0} : Set Cut.E) ⊆ t ⁻¹' Kᶜ := by
    rintro ⟨a,u⟩ ⟨_,rfl : u = 0⟩ hK
    exact hs hK ⟨a,rfl⟩
  obtain ⟨U,V,_,ho,hu,hv,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (hk.isClosed.isOpen_compl.preimage t.continuous) h
  have hn := inter_mem (ho.mem_nhds (hv (mem_singleton _)))
    (Metric.ball_mem_nhds (0:Cut.E) zero_lt_one)
  obtain ⟨v,⟨hv',hb⟩,hne⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hn)
      (self_mem_nhdsWithin (s := ({0}ᶜ : Set Cut.E))))
  refine ⟨v,hb,hne,hi.mono ?_⟩
  rintro _ hK ⟨⟨x,y⟩,⟨_,hy : y = v⟩,rfl⟩
  subst y
  exact hsub (show (x,v) ∈ U ×ˢ V from ⟨hu (mem_univ _),hv'⟩) hK

lemma pair_constant (B : Form X) (ht : Function.Injective t)
    (hz : d 1 z = 0) {D : Chain 3 Cut.E} (hD : d 2 D = push 2 unitSphere z) (a : S)
    (hv : v ∈ Metric.ball 0 1) :
    B.pair (level t z v) (normal t a D) = B.pair (level t z 0) (normal t a D) := by
  have h0 : (0 : Cut.E) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  obtain ⟨w,hw,hi⟩ := sweep t hz
    (((convex_ball (0 : Cut.E) 1).isPathConnected ⟨0,h0⟩).joinedIn _ h0 _ hv)
  have he := B.boundary w (normal t a D)
  have hd : d 2 (normal t a D) = normal t a (push 2 unitSphere z) := by
    rw [normal,d_push,hD]; rfl
  have hs : Disjoint (Metric.sphere (0:Cut.E) 1) (Metric.ball 0 1) :=
    Set.disjoint_left.mpr fun _ hx hy => (Metric.mem_ball.mp hy).ne (Metric.mem_sphere.mp hx)
  rw [hw,B.sub_left,hd,B.disjoint (rim_inside t a z) hi (strip_disjoint ht hs),add_zero,
    sub_eq_zero] at he
  exact he

end TwoLink.Singular.Cross
