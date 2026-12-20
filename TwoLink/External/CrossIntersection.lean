module

public import TwoLink.External.CrossParallel

/-!
# A relation in the exterior has isotropic slope

Fill the meridional term with a normal disk. Use the resulting chain
twice, shifting its parallel boundary once to the core and once to a
nearby parallel. Each shift avoids the other boundary sphere. Only the
normal disk contributes to the two pairings, with equal nonzero local
factors, so the boundary identity forces twice the product of the two
coefficients to vanish.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cross

open Set Topology Cut Local Product External.Diag

variable {X : Type} [TopologicalSpace X] {t : C(S × Cut.E,X)}
    {z : Chain 2 S} {D : Chain 3 Cut.E} {C : Chain 3 X} {m k : ℤ}

lemma shift_chain (B : Form X) (ht : Function.Injective t)
    (hz : d 1 z = 0) (hD : d 2 D = push 2 unitSphere z) (a b : S)
    (hC : d 2 C = m • level t z b.val - k • normal t a (push 2 unitSphere z))
    {u v : Cut.E} (hu : u ∈ Metric.ball 0 1) (hv : v ≠ u) (hc : Inside (strip t {u})ᶜ C) :
    ∃ A : Chain 3 X, d 2 A = m • level t z v ∧
      B.pair (level t z u) A = k • B.pair (level t z 0) (normal t a D) := by
  obtain ⟨w,hw,hi⟩ := avoid t hz b hu hv
  refine ⟨C + k • normal t a D + m • w,?_,?_⟩
  · have hd : d 2 (normal t a D) = normal t a (push 2 unitSphere z) := by
      rw [normal,d_push,hD]; rfl
    rw [map_add,map_add,map_zsmul,map_zsmul,hC,hd,hw,sub_add_cancel,zsmul_sub]
    abel
  · have h1 := B.disjoint (level_inside t z u) hc disjoint_compl_right
    have h2 := B.disjoint (level_inside t z u) hi (strip_disjoint ht disjoint_compl_right)
    rw [B.add_right,B.add_right,B.smul_right,B.smul_right,h1,h2,smul_zero,zero_add,
      add_zero,pair_constant B ht hz hD a hu]

theorem intersection [T2Space X] [ChartedSpace Model X] (B : Form X)
    (ht : IsOpenEmbedding t) {x : Ambient.H 2 S} (hz : Represents z x) (hx : x ≠ 0)
    (a b : S) (hc : Inside (range (core t))ᶜ C)
    (hC : d 2 C = m • level t z b.val - k • normal t a (push 2 unitSphere z)) :
    2*m*k = 0 := by
  have : Subsingleton (Ambient.H 2 Cut.E) := contractible_homology 1 _
  obtain ⟨D,hD⟩ := (hz.push unitSphere).zero_iff.mp (Subsingleton.elim _ _)
  obtain ⟨v,hv,hv0,hi⟩ := near hc
  have hu : (0 : Cut.E) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hsub : strip t {0} ⊆ range (core t) := by
    rintro _ ⟨⟨w,u⟩,⟨_,rfl : u = 0⟩,rfl⟩
    exact ⟨w,rfl⟩
  obtain ⟨P,hP,hP'⟩ := shift_chain B ht.injective hz.cycle hD a b hC
    hu hv0 (hc.mono (compl_subset_compl.mpr hsub))
  obtain ⟨Q,hQ,hQ'⟩ := shift_chain B ht.injective hz.cycle hD a b hC hv hv0.symm hi
  have he := B.boundary P Q
  rw [hP,hQ,B.smul_left,B.smul_left,hQ',hP',zsmul_eq_mul,zsmul_eq_mul] at he
  have hn : B.pair (level t z 0) (normal t a D) ≠ 0 := B.core_disk ht hz hx hD a
  have e : ((2*m*k : ℤ) : ℚ) * B.pair (level t z 0) (normal t a D) = 0 := by
    push_cast
    rw [← he]
    ring
  exact Int.cast_injective (α := ℚ) (((mul_eq_zero.mp e).resolve_right hn).trans
    Int.cast_zero.symm)

end TwoLink.Singular.Cross
