module

public import TwoLink.External.CrossDescent

/-!
# Products with classes in dimension zero

Project to one component of a product with a discrete space. On a
product with a single point, this projection is twice the original
chain on that component and zero on the others.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cross

open Set
open Ambient (H)
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def component (n : ℕ) (y : Y) : Chain n (X × Y) →+ Chain n X :=
  lift fun σ => if (σ (center n)).2 = y then single (ContinuousMap.fst.comp σ) else 0

lemma component_of [TotallyDisconnectedSpace Y] (y : Y) (σ : Simplex n (X × Y))
    (t : Delta n) : component n y (single σ) =
      if (σ t).2 = y then single (ContinuousMap.fst.comp σ) else 0 := by
  have he : (σ (center n)).2 = (σ t).2 :=
    (isPreconnected_range (ContinuousMap.snd.comp σ).continuous).subsingleton
      ⟨_,rfl⟩ ⟨_,rfl⟩
  rw [component,lift_single,he]

lemma d_component [TotallyDisconnectedSpace Y] (y : Y) (z : Chain (n+1) (X × Y)) :
    d n (component (n+1) y z) = component n y (d n z) := by
  have he : (d n (X := X)).comp (component (n+1) y) =
      (component n y).comp (d n) := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,d_single,map_sum]
    have hs (i : Fin (n+2)) : component n y (single (face σ i)) =
        if (σ (center (n+1))).2 = y then single (face (ContinuousMap.fst.comp σ) i) else 0 := by
      have hv : (face σ i (center n)).2 = (σ (center (n+1))).2 :=
        (isPreconnected_range (ContinuousMap.snd.comp σ).continuous).subsingleton
          ⟨incl i (center n),rfl⟩ ⟨_,rfl⟩
      rw [component,lift_single,hv]
      rfl
    rw [component_of y σ (center (n+1))]
    split <;> simp_all only [map_zsmul,map_zero,ite_true,ite_false,smul_zero,Finset.sum_const_zero,
      d_single]
  exact DFunLike.congr_fun he z

lemma component_horizontal (x y : Y) (a : Chain n X) :
    component n y (push n (Product.horizontal x) a) = if x = y then a else 0 := by
  rw [chain_sum a]
  have he (σ : Simplex n X) :
      component n y (single ((Product.horizontal x).comp σ)) =
        if x = y then single σ else 0 := by rw [component,lift_single]; rfl
  split <;> simp_all only [map_sum,map_zsmul,push_single,ite_true,ite_false,smul_zero,
    Finset.sum_const_zero]

lemma on_points {x : H 2 X} (o : H 2 X ≃+ ℤ) (hx : x ≠ 0)
    {a : Chain 2 X} (ha : Represents a x) [TotallyDisconnectedSpace Y] (p q : Y) (hp : p ≠ q)
    {m n : ℤ} (he : Represents (s20.mul a (m • single (ContinuousMap.const _ p) +
      n • single (ContinuousMap.const _ q))) 0) : m = 0 := by
  obtain ⟨z,hz⟩ := he.zero_iff.mp rfl
  have hu : (m : ℤ) • (2 : ℤ) • x = 0 := by
    have h : Represents (m • (2 : ℤ) • a) (m • (2 : ℤ) • x) := by
      unfold Represents at *
      rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,ha]
    apply h.zero_iff.mpr
    refine ⟨component 3 p z,?_⟩
    rw [d_component,hz,map_add,map_zsmul,map_zsmul,s20_single,s20_single]
    simp only [ContinuousMap.const_apply,map_add,map_zsmul,component_horizontal,
      ite_true,ite_eq_right hp.symm,smul_zero,add_zero]
  have he' := congrArg o hu
  have ho : o x ≠ 0 := (map_ne_zero_iff o o.injective).mpr hx
  rw [map_zsmul,map_zsmul,map_zero,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at he'
  exact (mul_eq_zero.mp he').resolve_right (mul_ne_zero (by decide) ho)

theorem pair_nonzero {x : H 2 X} (o : H 2 X ≃+ ℤ) (hx : x ≠ 0)
    {a : Chain 2 X} (ha : Represents a x) [TotallyDisconnectedSpace Y] (p q : Y)
    (hp : p ≠ q) (hy : ∀ t, t = p ∨ t = q)
    {b : Chain 0 Y} {y : H 0 Y} (hb : Represents b y) (hne : y ≠ 0) :
    ¬Represents (s20.mul a b) 0 := by
  intro h
  obtain ⟨m,n,rfl⟩ := HZero.pair_span p q hy y
  let u (t : Y) := single (ContinuousMap.const (Delta 0) t)
  have hc : Represents (m • u p + n • u q) (m • pt p + n • pt q) := by
    have hv := represents_zero_dim (m • u p + n • u q)
    rw [map_add,map_zsmul,map_zsmul] at hv
    exact hv
  have hs : Commutes a s21 s20 := by
    intro Z _ z
    rw [d_s21,ha.cycle,Op.zero_left,zero_add]
  have he := replace_right a s21 s20 hs hb hc h
  have hm := on_points o hx ha p q hp he
  rw [add_comm] at he
  have hn := on_points o hx ha q p hp.symm he
  exact hne (by rw [hm,hn,zero_smul,zero_smul,add_zero])

open SphereCharts

theorem sphere_nonzero {x : H 2 X} (o : H 2 X ≃+ ℤ) (hx : x ≠ 0)
    {a : Chain 2 X} (ha : Represents a x) {b : Chain 2 (Sphere 2)}
    {y : H 2 (Sphere 2)} (hb : Represents b y) (hne : y ≠ 0) :
    ¬Represents (s22.mul a b) 0 := by
  intro h
  have h1 : Commutes a s21 s20 := by
    intro Z _ z
    rw [d_s21,ha.cycle,Op.zero_left,zero_add]
  have h2 : Commutes a s22 s21 := by
    intro Z _ z
    rw [d_s22,ha.cycle,Op.zero_left,zero_add]
  have h3 : Commutes a s23 s22 := by
    intro Z _ z
    rw [d_s23,ha.cycle,Op.zero_left,zero_add]
  obtain ⟨v,t,hv,ht,he⟩ := descent_equiv a s22 s21 s23 h2 h3 (cover 2) (lower 1) hb hne h
  obtain ⟨w,u,hw,hu,hf⟩ := descent_equiv a s21 s20 s22 h1 h2 (cover 1) (lower 0) hv ht he
  have : Finite (Sphere 0) := Set.finite_univ_iff.mp
    (((Set.finite_singleton (-pole 0)).insert (pole 0)).subset (fun t _ => zero_pair t))
  exact pair_nonzero o hx ha (pole 0) (-pole 0)
    (ne_neg_of_mem_unit_sphere ℝ (pole 0)) zero_pair hw hu hf

end TwoLink.Singular.Cross
