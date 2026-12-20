module

public import TwoLink.External.SphereHomology
public import TwoLink.External.GPOutside
public import TwoLink.Ambient.Middle
public import TwoLink.Slice

/-!
# Embedded representatives for surgery in a filling exterior

Hopf's kernel theorem and general position apply to the actual exterior,
with its collar and prescribed disks. All maps of the representing
sphere to the marked four-sphere are nullhomotopic. No injectivity
theorem for the Hurewicz map is needed here.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Ambient TwoLink.Algebra

variable {m : ℕ} {L : TwoLink m} {x : L.Complement}
  {V : Cobordism (Sphere 4)} {F : V.Filling (fromSphere L)}
  {P : Type} [Group P] {φ : L.LinkGroup x →* P}

theorem exterior_representative (h : F.Marked (x := x) φ) (hp : H2Zero P)
    [PathConnectedSpace F.Outside] (z : H₂ F.Outside) :
    ∃ s : F.Embedded, push 2 s.map Hur.sphereClass = z := by
  obtain ⟨e,_⟩ := h
  obtain ⟨g,hg⟩ := Hur.kernel_sphere e z (hp.elim _ _)
  obtain ⟨s,⟨k⟩⟩ := GP.generalPosition F g
  exact ⟨s,by rw [push_homotopy 2 k,hg]⟩

theorem prime_representative (hm : 2 ≤ m)
    (h : F.Marked (x := x) (primeProjection (L.LinkGroup x)))
    [PathConnectedSpace F.Outside] (z : H₂ F.Outside) :
    ∃ s : F.Embedded, push 2 s.map Hur.sphereClass = z :=
  exterior_representative h (prime_quotient_is_slicing_group hm L x).h₂ z

/-- The same statement with any specified orientation of the domain
and with a prescribed image class in the ambient cobordism. -/
theorem surgery_sphere (o : Orientation₂) (h : F.Marked (x := x) φ) (hp : H2Zero P)
    [PathConnectedSpace F.Outside] (hF : F.Framable) (z : H₂ V.Space)
    (hz : z ∈ Set.range (push 2 F.inclusion)) :
    ∃ s : F.Embedded, Nonempty (Cobordism.Filling.Tube s) ∧
      push 2 (F.inclusion.comp s.map) (o 1) = z ∧
      ∃ y, ContinuousMap.Homotopic (V.mark.comp (F.inclusion.comp s.map))
        (ContinuousMap.const (Sphere 2) y) := by
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨e,_⟩ := h
  obtain ⟨_,ha⟩ := Hur.hopfKernel _ _ _ e o
  obtain ⟨g,hg⟩ := ha u (hp.elim _ _)
  obtain ⟨s,⟨k⟩⟩ := GP.generalPosition F g
  have ht := sphere_two_four_null (V.mark.comp (F.inclusion.comp s.map))
  refine ⟨s,hF s ht,?_,ht⟩
  rw [push_comp,push_homotopy 2 k,hg]

end TwoLink.External
