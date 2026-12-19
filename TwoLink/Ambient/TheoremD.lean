module

public import TwoLink.Ambient.Definite
public import TwoLink.Ambient.TheoremC

/-!
# Theorem D for definite intersection forms

Use the surgery manifold obtained by replacing the normal neighborhoods
by D³ × S¹. Comparison is made on ordinary degree-two homology of the
same link exterior, and on π₁ by the actual map to the surgery manifold.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient

open TwoLink.Algebra
open scoped ContDiff Manifold

/-- Real cohomology in degree two, represented by real functionals on
integral two-homology via universal coefficients. -/
abbrev Dual₂ (X : Type) [TopologicalSpace X] := H₂ X →+ ℝ

abbrev Form (X : Type) [TopologicalSpace X] := Intersection (Dual₂ X)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Link X m} {Q : Form X}

def Link.includeMap (L : Link X m) : C(L.Exterior,X) := ⟨Subtype.val,continuous_subtypeVal⟩

/-- Required comparison data for the surgery on the original link.
The two subdiagrams are the Thom and Mayer-Vietoris sequences. Matching
functionals have equal squares since intersections are computed on the
common exterior. No definiteness on Z is part of the input. -/
structure SurgeryComparison (L : Link X m) (Q : Form X) where
  Z : Type
  [top : TopologicalSpace Z]
  [atlas : ChartedSpace (E 4) Z]
  compact : CompactSpace Z
  smooth : IsManifold (𝓡 4) ∞ Z
  connected : PathConnectedSpace Z
  x : L.Exterior
  j : C(L.Exterior,Z)
  vanKampen : Function.Bijective (FundamentalGroup.map j x)
  z : H₂ (Sphere 2)
  integral : H₂ X →+ H₂ X →+ ℤ
  thom_inj : Function.Injective (push 2 L.includeMap)
  thom_exact : ∀ a, (∀ i, integral a (L.classOf z i) = 0) →
    ∃ b, push 2 L.includeMap b = a
  tube : (Fin m → ℤ) →+ H₂ L.Exterior
  bounds : ∀ t, push 2 L.includeMap (tube t) = 0
  mv_kernel : ∀ b, push 2 j b = 0 → ∃ t, tube t = b
  mv_onto : Function.Surjective (push 2 j)
  form : Form Z
  common : ∀ (u : Dual₂ X) (v : Dual₂ Z),
    (∀ b, u (push 2 L.includeMap b) = v (push 2 j b)) → Q u u = form v v
  forms : ∀ μ : Fin m → FundamentalGroup Z (j x),
    AbelianBasis μ → Nonempty (DeRham μ form)

attribute [instance] SurgeryComparison.top SurgeryComparison.atlas

namespace SurgeryComparison

variable (s : SurgeryComparison L Q)

include s in
theorem old_iso (h : L.Null) : Function.Bijective (push 2 L.includeMap) :=
  ⟨s.thom_inj,fun a => s.thom_exact a (fun i => by rw [h i s.z,map_zero])⟩

theorem new_iso : Function.Bijective (push 2 s.j) := by
  refine ⟨?_,s.mv_onto⟩
  intro a b he
  obtain ⟨t,ht⟩ := s.mv_kernel (a-b) (by rw [map_sub,he,sub_self])
  apply sub_eq_zero.mp
  rw [← ht]
  exact s.thom_inj ((s.bounds t).trans (map_zero _).symm)

/-- Carry a functional on Z back to a functional on X. -/
def transfer (h : L.Null) (v : Dual₂ s.Z) : Dual₂ X :=
  (v.comp (push 2 s.j)).comp
    (AddEquiv.ofBijective (push 2 L.includeMap) (s.old_iso h)).symm.toAddMonoidHom

theorem transfer_push (h : L.Null) (v : Dual₂ s.Z) (b : H₂ L.Exterior) :
    s.transfer h v (push 2 L.includeMap b) = v (push 2 s.j b) := by
  let e := AddEquiv.ofBijective (push 2 L.includeMap) (s.old_iso h)
  change v (push 2 s.j (e.symm (e b))) = _
  rw [e.symm_apply_apply]

theorem transfer_nonzero (h : L.Null) (v : Dual₂ s.Z) (hv : v ≠ 0) :
    s.transfer h v ≠ 0 := by
  intro he
  apply hv
  apply AddMonoidHom.ext
  intro b
  obtain ⟨a,rfl⟩ := s.mv_onto b
  rw [← s.transfer_push h,he]
  rfl

theorem definite (h : L.Null) (hq : Definite Q) : Definite s.form := by
  have he (v : Dual₂ s.Z) : Q (s.transfer h v) (s.transfer h v) = s.form v v :=
    s.common _ _ (s.transfer_push h v)
  rcases hq with hp|hn
  · left
    intro v hv
    rw [← he]
    exact hp _ (s.transfer_nonzero h v hv)
  · right
    intro v hv
    rw [← he]
    exact hn _ (s.transfer_nonzero h v hv)

theorem test (dim : Magnus.DimensionTheorem) (h : L.Null) (hq : Definite Q)
    {μ : Fin m → L.GroupAt s.x} (basis : AbelianBasis μ) : NilTest μ := by
  let u := FundamentalGroup.map s.j s.x
  have hb : AbelianBasis (u ∘ μ) := (basis_comp u basis).mpr
    (MulEquiv.ofBijective u s.vanKampen).abelianizationCongr.bijective
  obtain ⟨M⟩ := s.forms _ hb
  have lifts := M.lifts (s.definite h hq)
  have pull : JetLifts ℝ μ := by
    intro n hn N B hs
    obtain ⟨J,hJ⟩ := lifts n hn N B hs
    let J' : Jet (L.GroupAt s.x) (Square ℝ N) n := {
      c := fun g => J.c (u g)
      zero := fun g => J.zero _
      one := fun k hk => by rw [map_one]; exact J.one k hk
      mul := fun a b k hk => by rw [map_mul]; exact J.mul _ _ k hk
    }
    exact ⟨J',hJ⟩
  exact pull.test dim basis

end SurgeryComparison

/-- Theorem D, positive case, local to a given nullhomologous link. -/
theorem theoremD_definite (a : ClosedFour X) (geo : Geometry X) (hom : HomologyFacts)
    (pf : ParafreeInput) (dim : Magnus.DimensionTheorem)
    (h : L.Null) (hq : Definite Q) (s : SurgeryComparison L Q) : L.Slice := by
  obtain ⟨d⟩ := geo.surgery a L h s.x
  exact (theoremC a geo hom pf h d.mark.basis).mpr (s.test dim h hq d.mark.basis)

end TwoLink.Ambient
