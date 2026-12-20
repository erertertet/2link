module

public import TwoLink.External.Radial
public import TwoLink.External.Sphere
public import TwoLink.Ambient.TheoremC
import TwoLink.ParafreeProof.FiniteNil

/-!
# The epimorphism case of the slicing criterion

A surjection onto a slicing group carries any marking to a marking.
On abelianizations, use Hopficity to show that the particular map
induced by the surjection is an isomorphism. The geometric step uses
the surgery construction for product fillings and then radial inclusion.
-/

@[expose] public section
noncomputable section

namespace TwoLink

open TwoLink.Algebra Ambient

variable {m : ℕ} {G P : Type} [Group G] [Group P]

theorem Ambient.Marking.target_of_surjective {μ : Fin m → G}
    (hμ : Marking μ) {q : G →* P} (hq : Function.Surjective q)
    (s : SlicingGroup m P) : Target μ q := by
  refine ⟨⟨s.fp,s.h₂,s.h₃,s.h₄⟩,normal_generators_map hμ.normal hq,
    (basis_comp q hμ.basis).mpr ?_⟩
  have hs : Function.Surjective (Group.Abelianization.map q) := by
    intro y
    obtain ⟨z,rfl⟩ := Group.Abelianization.surjective_of _ y
    obtain ⟨x,rfl⟩ := hq z
    exact ⟨Group.Abelianization.of x,rfl⟩
  let e : Group.Abelianization G ≃* Group.Abelianization P :=
    (MulEquiv.ofBijective _ hμ.basis).symm.trans s.ab.some
  have : Group.FG (Group.Abelianization (FreeGroup (Fin m))) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of _)
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (f := Group.Abelianization.map (FreeGroup.lift μ)) hμ.basis.2
  have hi := NilFinite.hopfian (f := e.symm.toMonoidHom.comp (Group.Abelianization.map q))
    (e.symm.surjective.comp hs)
  exact ⟨fun _ _ h => hi (congrArg e.symm h),hs⟩

/-- The remaining input at each link is a marked surgery construction.
This includes the local moves, end theory and bordism trace of Theorem C. -/
theorem cochran_of_surgery
    (hopf : HopfKernel) (hur : HurewiczTwo)
    (surgery : ∀ (n : ℕ), 2 ≤ n → ∀ (L : TwoLink n) (x : L.Complement),
      Nonempty (SurgeryData (fromSphere L) x)) : CochranCriterion := by
  have : SimplyConnectedSpace (Sphere 4) := External.simplyConnected_sphere (by decide)
  intro n hn L x Q _ q hq s
  obtain ⟨d⟩ := surgery n hn L x
  obtain ⟨B,_⟩ := d.realize hopf hur (d.mark.target_of_surjective hq s)
  exact ⟨Radial.balls B⟩

end TwoLink
