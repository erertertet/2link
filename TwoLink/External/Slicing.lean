module

public import TwoLink.External.SurgerySphere
public import TwoLink.External.SingularSphere
public import TwoLink.External.Cochran
public import TwoLink.External.Novikov

/-!
# Slicing using only the trace for the chosen quotient

For a marking of the exterior by the prime quotient, only the geometric
cut on an embedded sphere remains in the local step. Hopf's theorem,
general position and nullhomotopy in the marked sphere are proved here
or in the imported modules. The remaining inputs are displayed explicitly.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open TwoLink.Algebra TwoLink.Ambient TwoLink.Ambient.Surgery

variable {m : ℕ} {L : TwoLink m} {x : L.Complement}

/-- Correct the second homology of the marked cobordism using the
integral descent. The hypotheses concern only marked fillings of this
one link. -/
theorem correct_on_sphere {P : Type} [Group P] {φ : L.LinkGroup x →* P}
    (hp : H2Zero P) (o : Orientation₂)
    (dual : ∀ v : MarkedState (L := fromSphere L) (x := x) φ, v.val.V.Duality)
    (lift : ∀ v : MarkedState (L := fromSphere L) (x := x) φ,
      Function.Surjective (push 2 v.val.F.inclusion))
    (cut : ∀ (v : MarkedState (L := fromSphere L) (x := x) φ) (s : v.val.F.Embedded),
      Nonempty (Cobordism.Filling.Tube s) →
        ∃ w, Nonempty (Candidate.Change o v.val w x s (dual v)))
    (initial : Nonempty (MarkedState (L := fromSphere L) (x := x) φ)) :
    ∃ w : MarkedState (L := fromSphere L) (x := x) φ, Subsingleton (H₂ w.val.V.Space) := by
  have : Subsingleton (H₂ (Sphere 4)) := sphere_h₂_zero (by decide)
  let W := MarkedState (L := fromSphere L) (x := x) φ
  let step (v w : W) := ∃ s : v.val.F.Embedded,
    Nonempty (Candidate.Change o v.val w.val x s (dual v))
  let data := fun v : W => (dual v).stage
  have op : SingleSurgery data step := by
    intro v z _ _
    let _ := v.val.connected
    obtain ⟨s,ht,he,_⟩ := surgery_sphere o v.property hp v.val.framing z (lift v z)
    obtain ⟨w,⟨c⟩⟩ := cut v s ht
    refine ⟨⟨w,c.marked v.property⟩,⟨s,⟨c⟩⟩,?_⟩
    change s.cls o = z at he
    subst z
    exact ⟨_,_,c.homology,c.relative⟩
  obtain ⟨v⟩ := initial
  obtain ⟨w,_,hl,_,_⟩ := finish data step op v
  exact ⟨w,hl.2.subsingleton⟩

/-- The remaining end identification is used only when the corrected
cobordism has trivial second homology. -/
theorem product_of_endTheory (ends : Cobordism.EndTheory (Sphere 4))
    (V : Cobordism (Sphere 4)) [Subsingleton (H₂ V.Space)] : Nonempty V.Product := by
  have : Subsingleton (H₂ (Sphere 4)) := sphere_h₂_zero (by decide)
  have bij (f : H₂ (Sphere 4) →+ H₂ V.Space) : Function.Bijective f :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
  exact ends.relative_product V (ends.duality_whitehead V (bij _) (bij _))
    (AddMonoidHom.ext (fun _ => Subsingleton.elim _ _))

/-- The geometric construction is required only for the concrete
prime epimorphism. -/
theorem slice_of_prime_surgery (hm : 2 ≤ m) (x : L.Complement)
    (μ : Fin m → L.LinkGroup x) (hn : Subgroup.normalClosure (Set.range μ) = ⊤)
    (trace : Target μ (primeProjection (L.LinkGroup x)) →
      Nonempty (Bordism.Construction (L := fromSphere L) (x := x) μ
        (primeProjection (L.LinkGroup x))))
    (dual : ∀ v : Candidate (fromSphere L), v.V.Duality)
    (handles : ∀ v : Candidate (fromSphere L), v.F.Handles x)
    (cut : ∀ (v : Candidate (fromSphere L)) (s : v.F.Embedded),
      Nonempty (Cobordism.Filling.Tube s) →
        ∃ w, Nonempty (Candidate.Change Singular.orientation₂ v w x s (dual v)))
    (ends : Cobordism.EndTheory (Sphere 4)) : SmoothlySlice L := by
  obtain ⟨T⟩ := hasProductTube hm L
  have mark : Marking μ := ⟨hn,T.basis hm hn⟩
  have t := mark.target_of_surjective (primeProjection_surjective (L.LinkGroup x))
    (prime_quotient_is_slicing_group hm L x)
  obtain ⟨c⟩ := trace t
  obtain ⟨w,hw⟩ := correct_on_sphere (x := x) t.h₂ Singular.orientation₂ (fun v => dual v.val)
    (fun v => Cobordism.Filling.inclusion_surjective t mark.basis v.property (handles v.val))
    (fun v => cut v.val) (c.initial t)
  obtain ⟨D⟩ := product_of_endTheory ends w.val.V
  exact ⟨Radial.balls (D.balls w.val.F)⟩

end TwoLink.External
