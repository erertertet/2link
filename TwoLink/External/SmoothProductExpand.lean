module

public import TwoLink.External.SmoothProductFrame
public import TwoLink.External.SurgeryPolar
public import TwoLink.External.NormalForm

/-!
# Expanding a transverse field to a smooth map

Along the zero section the two restrictions of the differential are
the derivative of the component and the chosen transverse frame.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.SmoothProduct

open Set Filter Topology Function Metric Manifold SurgerySpace ProductTube
open scoped ContDiff Manifold

abbrev M := Model 2 1

def expand (f : Sphere 2 → E 4) (A : Sphere 2 → Frame) (p : Tube) : E 4 :=
  f p.1 + A p.1 p.2

variable {f : Sphere 2 → E 4} {A : Sphere 2 → Frame}

lemma core (f : Sphere 2 → E 4) (A : Sphere 2 → Frame) (x : Sphere 2) :
    expand f A (x,0) = f x := by simp [expand]

lemma smooth (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ,Frame) ∞ A) : ContMDiff M (𝓡 4) ∞ (expand f A) :=
  (hf.comp contMDiff_fst).add ((hA.comp contMDiff_fst).clm_apply contMDiff_snd)

lemma horizontal (hs : ContMDiff M (𝓡 4) ∞ (expand f A))
    (x : Sphere 2) (v : TangentSpace (𝓡 2) x) :
    mvfderiv M (expand f A) (x,0) (v,0) = mvfderiv (𝓡 2) f x v := by
  have hi : MDifferentiableAt (𝓡 2) M (fun z => (id z,(0:E 2))) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h := mvfderiv_comp_apply x (f := fun z => (id z,(0:E 2)))
    ((hs _).mdifferentiableAt (by simp)) hi v
  have e : expand f A ∘ (fun z => (id z,(0:E 2))) = f := funext (core f A)
  rw [e,mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
    mfderiv_id,mfderiv_const] at h
  exact h.symm

lemma vertical (hs : ContMDiff M (𝓡 4) ∞ (expand f A))
    (x : Sphere 2) (w : E 2) :
    mvfderiv M (expand f A) (x,0) (0,w) = A x w := by
  have hi : MDifferentiableAt (𝓡 2) M (fun z => (x,id z)) (0:E 2) :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := mvfderiv_comp_apply (0:E 2) (f := fun z => (x,id z))
    ((hs _).mdifferentiableAt (by simp)) hi w
  have e : expand f A ∘ (fun z => (x,id z)) = fun z => f x + A x z := rfl
  rw [e,mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
    mfderiv_const,mfderiv_id,mvfderiv_eq_fderiv,fderiv_const_add,ContinuousLinearMap.fderiv] at h
  exact h.symm

lemma square (hs : ContMDiff M (𝓡 4) ∞ (expand f A))
    (ht : transverse f A) (x : Sphere 2) :
    Injective (mfderiv M (𝓡 4) (expand f A) (x,0)) := by
  have hi : Injective (mvfderiv M (expand f A) (x,0)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v,w⟩ he
    let u₁ : TangentSpace M ((x,0):Tube) := (v,0)
    let u₂ : TangentSpace M ((x,0):Tube) := (0,w)
    have hsum : u₁ + u₂ = (v,w) := Prod.ext (add_zero _) (zero_add _)
    have ha := map_add (mvfderiv M (expand f A) (x,0)) u₁ u₂
    have hb : mvfderiv (𝓡 2) f x v + A x w = 0 := by
      exact (congrArg₂ (· + ·) (horizontal hs x v) (vertical hs x w)).symm.trans
        (ha.symm.trans ((congrArg (mvfderiv M (expand f A) (x,0)) hsum).trans he))
    obtain ⟨hv,hw⟩ := ht _ _ _ hb
    exact Prod.ext hv hw
  exact fun _ _ he => hi (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) _) he)

lemma immersion {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 4) Y]
    [IsManifold (𝓡 4) ∞ Y] {g : Tube → Y} {x : Tube}
    (hs : ContMDiff M (𝓡 4) ∞ g) (hd : Injective (mfderiv M (𝓡 4) g x)) :
    IsImmersionAt M (𝓡 4) ∞ g x := by
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall hs)
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hd) ?_
  · simp [ModelWithCorners.IsInteriorPoint,M,Model]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro D h
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,h]),by simp⟩

end TwoLink.External.SmoothProduct
