module

public import TwoLink.Ambient.Cobordism

/-!
# Transporting the actual balls and the exterior marking

A marked relative product is used only through its restriction, the
chain rule, and a collar. The induced diagram of fundamental groups is
based at the image of the chosen point of the link exterior.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open Manifold
open scoped ContDiff Manifold unitInterval

/-- A marking on a group homomorphism realized by a particular based map. -/
def Realizes {A Y P : Type} [TopologicalSpace A] [TopologicalSpace Y] [Group P]
    (f : C(A,Y)) {x : A} (φ : FundamentalGroup A x →* P) : Prop :=
  ∃ e : FundamentalGroup Y (f x) ≃* P,
    e.toMonoidHom.comp (FundamentalGroup.map f x) = φ

theorem Realizes.transport {A Y Z P : Type} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace Z] [Group P] {f : C(A,Y)} {g : C(A,Z)} {x : A}
    {φ : FundamentalGroup A x →* P} (h : Realizes f φ) (e : Y ≃ₜ Z)
    (hg : e.toContinuousMap.comp f = g) : Realizes g φ := by
  subst g
  obtain ⟨a,ha⟩ := h
  let u := FundamentalGroup.map e.toContinuousMap (f x)
  have hu : Function.Bijective u := by
    let b := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
    let c := b.fullyFaithfulFunctor.homEquiv (X := FundamentalGroupoid.mk (f x))
      (Y := FundamentalGroupoid.mk (f x))
    constructor
    · intro p q hp
      exact CategoryTheory.End.ext (c.injective (congrArg CategoryTheory.End.asHom hp))
    · intro q
      obtain ⟨p,hp⟩ := c.surjective q.asHom
      exact ⟨.of p,CategoryTheory.End.ext hp⟩
  let v := MulEquiv.ofBijective u hu
  refine ⟨v.symm.trans a,?_⟩
  rw [← ha]
  apply MonoidHom.ext
  intro γ
  have he : FundamentalGroup.map (e.toContinuousMap.comp f) x γ =
      v (FundamentalGroup.map f x γ) := by
    rcases γ with ⟨⟨p⟩⟩
    rfl
  change a (v.symm (FundamentalGroup.map (e.toContinuousMap.comp f) x γ)) = _
  rw [he,v.symm_apply_apply]
  rfl

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Link X m} {V : Cobordism X}

namespace Cobordism.Product

variable (P : V.Product) (F : V.Filling L)

theorem injective : Set.InjOn P.coord V.region := by
  intro x hx y hy e
  let a : V.Space := ⟨x,hx⟩
  let b : V.Space := ⟨y,hy⟩
  have eq : P.coord a.val = P.coord b.val := e
  rw [P.agrees,P.agrees] at eq
  exact congrArg Subtype.val (P.homeo.injective (show P.homeo a = P.homeo b from
    Prod.ext (congrArg (fun x : X × ℝ => x.1) eq)
      (Subtype.ext (congrArg (fun x : X × ℝ => x.2) eq))))

theorem interior_height {y : V.Y} (hy : y ∈ interior V.region) :
    (P.coord y).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  let p : V.Space := ⟨y,interior_subset hy⟩
  have ne (z : V.Space) (hz : z.val ∈ frontier V.region) (eq : P.homeo p = P.homeo z) :
      False := by
    have h : p = z := P.homeo.injective eq
    subst z
    exact hz.2 hy
  change (P.coord p.val).2 ∈ _
  rw [P.agrees]
  refine ⟨(P.homeo p).2.property.1.lt_of_ne ?_,(P.homeo p).2.property.2.lt_of_ne ?_⟩
  · intro he
    apply ne (V.incoming.endMap (P.homeo p).1)
    · rw [V.boundary]
      exact Or.inl ⟨_,rfl⟩
    rw [P.bottom]
    exact Prod.ext rfl (Subtype.ext he.symm)
  · intro he
    apply ne (V.outgoing.endMap (P.homeo p).1)
    · rw [V.boundary]
      exact Or.inr ⟨_,rfl⟩
    rw [P.top]
    exact Prod.ext rfl (Subtype.ext he)

theorem disk_height (i : Fin m) {u : E 3} (hu : u ∈ Metric.closedBall 0 1) :
    (P.coord (F.disk i u)).2 ∈ Set.Ico (0 : ℝ) 1 := by
  rcases (Metric.mem_closedBall.mp hu).lt_or_eq with h|h
  · exact Set.Ioo_subset_Ico_self (P.interior_height (F.interior i (Metric.mem_ball.mpr h)))
  · let z : Sphere 2 := ⟨u,Metric.mem_sphere.mpr h⟩
    have e : F.disk i u = (V.incoming.endMap (L.sphere i z)).val := F.boundary i z
    rw [e,P.agrees,P.bottom]
    exact ⟨le_rfl,zero_lt_one⟩

/-- Use a common radial subcollar. Immersion is preserved by the actual
manifold derivative chain rule. -/
def balls : L.Balls where
  disk i := P.coord ∘ F.disk i
  smooth i x hx := (P.smooth _ (F.into i hx)).comp x (F.smooth i x hx)
  immersion i x hx := by
    have a := (P.smooth _ (F.into i hx)).mdifferentiableAt (by simp)
    have b := (F.smooth i x hx).mdifferentiableAt (by simp)
    rw [mfderiv_comp x a b]
    exact (P.immersion _ (F.into i hx)).comp (F.immersion i x hx)
  inj i := P.injective.comp (F.inj i) (F.into i)
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    have e := P.injective (F.into j hv) (F.into i hu) he
    exact Set.disjoint_left.mp (F.disjoint hij) ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  height i _ hu := P.disk_height F i hu
  interior i _ hu := (P.interior_height (F.interior i hu)).1
  collar := by
    obtain ⟨a,ha,ha',h⟩ := F.collar
    obtain ⟨d,hd,k⟩ := P.collar
    refine ⟨max a (1-d),lt_of_lt_of_le ha (le_max_left _ _),
      max_lt ha' (by linarith),?_⟩
    intro i x r hr
    have hh := max_le_iff.mp hr.1
    rw [Function.comp_apply,h i x r ⟨hh.1,hr.2⟩]
    exact k _ _ ⟨sub_nonneg.mpr hr.2,by linarith [hh.2]⟩

/-- The complement of the three-balls is carried to the new complement
by restriction of the same marked homeomorphism. -/
def outside : F.Outside ≃ₜ (P.balls F).Exterior := by
  apply P.homeo.subtype
  intro p
  constructor
  · intro h i u hu he
    exact h i u hu (P.injective (F.into i hu) p.property (he.trans (P.agrees p).symm))
  · intro h i u hu he
    exact h i u hu ((congrArg P.coord he).trans (P.agrees p))

theorem marked {x : L.Exterior} {G : Type} [Group G] {φ : L.GroupAt x →* G}
    (h : F.Marked φ) : Realizes (P.balls F).bottom φ := by
  apply Realizes.transport (f := F.bottom) h (P.outside F)
  apply ContinuousMap.ext
  intro y
  exact Subtype.ext (P.bottom y.val)

end Cobordism.Product
end TwoLink.Ambient
