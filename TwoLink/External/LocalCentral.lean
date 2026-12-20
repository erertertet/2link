module

public import TwoLink.External.LocalTransport
public import TwoLink.DetectH2

/-!
# Detecting group homology by lifting local transport

For a bar two-cocycle we form the central extension with factor set
minus that cocycle. Its obstruction on edge values is closed near the
diagonal. A primitive lifts the transport, and conversely a lift supplies
a primitive. This works with unnormalized cocycles and arbitrary abelian
coefficients.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LocalCochain

open Set Topology Filter TwoLink.Algebra
open Path.Homotopic.Quotient renaming mk → pathClass

variable {G B : Type} [Group G] [AddCommGroup B] {c : G → G → B}

/-- The sign convention makes a section have coboundary `c`. -/
@[ext] structure Central (hc : Bar.Cocycle c) where
  base : G
  coord : B

namespace Central

variable (hc : Bar.Cocycle c)

include hc in
lemma left (x : G) : c 1 x = c 1 1 := by
  have h := hc 1 1 x
  rw [one_mul,one_mul] at h
  exact (add_right_cancel h).symm

include hc in
lemma right (x : G) : c x 1 = c 1 1 := by
  have h := hc x 1 1
  rw [mul_one,one_mul] at h
  exact add_right_cancel h

instance : Group (Central hc) where
  mul x y := ⟨x.base * y.base, x.coord + y.coord - c x.base y.base⟩
  one := ⟨1,c 1 1⟩
  inv x := ⟨x.base⁻¹,c 1 1 + c x.base⁻¹ x.base - x.coord⟩
  mul_assoc x y z := by
    refine Central.ext (mul_assoc _ _ _) ?_
    change x.coord + y.coord - c x.base y.base + z.coord - c (x.base * y.base) z.base =
      x.coord + (y.coord + z.coord - c y.base z.base) - c x.base (y.base * z.base)
    calc
      _ = x.coord + y.coord + z.coord -
          (c x.base y.base + c (x.base * y.base) z.base) := by abel
      _ = _ := by rw [hc]; abel
  one_mul x := by
    refine Central.ext (one_mul _) ?_
    change c 1 1 + x.coord - c 1 x.base = x.coord
    rw [left hc x.base]; abel
  mul_one x := by
    refine Central.ext (mul_one _) ?_
    change x.coord + c 1 1 - c x.base 1 = x.coord
    rw [right hc x.base,add_sub_cancel_right]
  inv_mul_cancel x := by
    refine Central.ext (inv_mul_cancel _) ?_
    change c 1 1 + c x.base⁻¹ x.base - x.coord + x.coord - c x.base⁻¹ x.base = c 1 1
    abel

def proj : Central hc →* G where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem surj : Function.Surjective (proj hc) := fun x => ⟨⟨x,0⟩,rfl⟩

lemma coord_eq {x y z : Central hc} (h : x * y = z) :
    x.coord + y.coord = c x.base y.base + z.coord := by
  have he : x.coord + y.coord - c x.base y.base = z.coord := congrArg coord h
  rw [add_comm (c x.base y.base),← he,sub_add_cancel]

lemma coboundary (σ : G →* Central hc) (hs : ∀ g, proj hc (σ g) = g) :
    ∃ b : G → B, ∀ x y, b x + b y = c x y + b (x*y) := by
  refine ⟨fun g => (σ g).coord,fun x y => ?_⟩
  have e := coord_eq hc (map_mul σ x y).symm
  change _ = c (proj hc (σ x)) (proj hc (σ y)) + _ at e
  rw [hs,hs] at e
  exact e

end Central

section

variable {X : Type} [TopologicalSpace X] {a : X → X → G}

def obstruction (a : X → X → G) (c : G → G → B) (x y z : X) := c (a y z) (a x y)

theorem Flat.closed (ha : Flat a) (hc : Bar.Cocycle c) : Closed univ (obstruction a c) := by
  intro p _
  obtain ⟨U,hU,e⟩ := ha p
  refine ⟨U,hU,fun w hw x hx y hy z hz => ?_⟩
  have eq := hc (a y z) (a x y) (a w x)
  rw [e _ hx _ hy _ hz,e _ hw _ hx _ hy] at eq
  exact eq.symm

theorem Flat.lift (ha : Flat a) (hc : Bar.Cocycle c) {b : X → X → B}
    (hb : Primitive univ (obstruction a c) b) :
    Flat (fun x y => (⟨a x y,b x y⟩ : Central hc)) := by
  intro p
  obtain ⟨U,hU,e⟩ := ha p
  obtain ⟨V,hV,f⟩ := hb p (mem_univ _)
  refine ⟨_,inter_mem hU hV,fun x hx y hy z hz =>
    Central.ext (e _ hx.1 _ hy.1 _ hz.1) ?_⟩
  have eq : b x y + b y z - b x z = c (a y z) (a x y) := f _ hx.2 _ hy.2 _ hz.2
  change b y z + b x y - c (a y z) (a x y) = b x z
  rw [add_comm,← eq, sub_sub_cancel]

variable [LocallyPathConnectedSpace X]

lemma exact_of_lift {T : VK.Transport X G} (ha : Integrates T a) (hc : Bar.Cocycle c)
    {S : VK.Transport X (Central hc)} (hS : ∀ {x y : X} (q : Path x y),
      Central.proj hc (S.val q) = T.val q)
    {l : X → X → Central hc} (hl : Integrates S l) : Exact univ (obstruction a c) := by
  have hp : Integrates T (fun x y => Central.proj hc (l x y)) := by
    intro p
    obtain ⟨U,hU,h⟩ := hl.map (Central.proj hc) p
    exact ⟨U,hU,fun q hq => (hS q).symm.trans (h q hq)⟩
  refine ⟨fun x y => (l x y).coord,fun p _ => ?_⟩
  obtain ⟨U,hU,e⟩ := hl.flat p
  obtain ⟨V,hV,f⟩ := ha.identify hp p
  refine ⟨_,inter_mem hU hV,fun x hx y hy z hz => ?_⟩
  rw [obstruction,f y hy.2 z hz.2,f x hx.2 y hy.2]
  have h := Central.coord_eq hc (e _ hx.1 _ hy.1 _ hz.1)
  rw [δ,add_comm,h,add_sub_cancel_right]
  rfl

theorem split_of_exact {x : X} {T : VK.Transport X (FundamentalGroup X x)}
    (id : ∀ g, T.representation x g = g)
    {a : X → X → FundamentalGroup X x} (ha : Integrates T a)
    {c : FundamentalGroup X x → FundamentalGroup X x → B} (hc : Bar.Cocycle c)
    (he : Exact univ (obstruction a c)) :
    ∃ b : FundamentalGroup X x → B, ∀ g h, b g + b h = c g h + b (g*h) := by
  obtain ⟨b,hb⟩ := he
  obtain ⟨S,hS⟩ := (ha.flat.lift hc hb).integral
  refine Central.coboundary hc (S.representation x) (fun g => ?_)
  conv => rhs; rw [← id g]
  change Central.proj hc (S.classVal g.toPath) = T.classVal g.toPath
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [← hq]
  exact (hS.map (Central.proj hc)).unique ha
    (fun _ => ⟨_,univ_mem,fun _ _ _ _ => rfl⟩) q

end

theorem cyclic_lift {H K : Type} [Group H] [Group K] (e : K ≃* Multiplicative ℤ)
    (φ : K →* G) (π : H →* G) (hπ : Function.Surjective π) :
    ∃ ψ : K →* H, ∀ g, π (ψ g) = φ g := by
  obtain ⟨z,hz⟩ := hπ (φ (e.symm (Multiplicative.ofAdd 1)))
  refine ⟨(zpowersHom H z).comp e.toMonoidHom,fun g => ?_⟩
  change π (z ^ (e g).toAdd) = φ g
  rw [map_zpow,hz,← map_zpow,← map_zpow]
  have eq : Multiplicative.ofAdd (1 : ℤ) ^ (e g).toAdd = e g := by
    apply Multiplicative.toAdd.injective
    change (e g).toAdd • (1 : ℤ) = (e g).toAdd
    simp
  rw [eq,e.symm_apply_apply]

variable {D X ι : Type} [MetricSpace D] [PathConnectedSpace D] [LocallyPathConnectedSpace D]
  [MetricSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A cyclic overlap carries no obstruction to lifting monodromy. -/
theorem cyclic_exact {a : D → D → G} {T : VK.Transport D G} (ha : Integrates T a)
    (hc : Bar.Cocycle c) (y : D) (e : FundamentalGroup D y ≃* Multiplicative ℤ)
    (chart : ∀ p : D, ∃ U : Set D, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected U) :
    Exact univ (obstruction a c) := by
  obtain ⟨ψ,hψ⟩ := cyclic_lift e (T.representation y) _ (Central.surj hc)
  obtain ⟨S,hS⟩ := T.lift y _ (Central.surj hc) ψ hψ
  obtain ⟨_,hl⟩ := edges chart S
  exact exact_of_lift ha hc hS hl

theorem h₂_zero_of_restriction (x : X) (y : D) (f : ι → C(D,X))
    (e : FundamentalGroup D y ≃* Multiplicative ℤ)
    (chart : ∀ p : D, ∃ U : Set D, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected U)
    (chart' : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected U)
    (desc : ∀ (A : Type) [AddCommGroup A] (k : X → X → X → A),
      Closed univ k → (∀ i, Exact univ (fun a b d => k (f i a) (f i b) (f i d))) →
        Exact univ k) :
    H2Zero (FundamentalGroup X x) := by
  apply Bar.h₂_of_splittings
  intro A _ _ c hc
  obtain ⟨T,id⟩ := VK.Transport.realize (MonoidHom.id (FundamentalGroup X x))
  obtain ⟨a,ha⟩ := edges chart' T
  exact split_of_exact id ha hc (desc A _ (ha.flat.closed hc) fun i =>
    cyclic_exact (ha.pull (f i)) hc y e chart)

end TwoLink.External.LocalCochain
