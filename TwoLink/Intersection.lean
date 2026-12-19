module

public import TwoLink.Crossed

/-!
# Subgroups of B ∗ F(Y)

Two consequences usually obtained from the Kurosh theorem are proved
directly. The intersection with B is a retract, with the retraction
killing all other double cosets. If all intersections with conjugates
of B are free, the subgroup is free.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {G L Y : Type} [Group G] [Group L] {B C : Subgroup G} {z : Y → G}

namespace Adapted

open Classical in
def patch (φ : ∀ g : G, ↥(C ⊓ conjSub g B) →* L) (g : G) (c : C) : L :=
  if h : (c : G) ∈ conjSub g B then φ g ⟨_,c.property,h⟩ else 1

lemma patch_of_mem (φ : ∀ g : G, ↥(C ⊓ conjSub g B) →* L) {g : G} {c : C}
    (hc : (c : G) ∈ conjSub g B) : patch φ g c = φ g ⟨_,c.property,hc⟩ := by
  rw [patch, dite_eq_left hc]

lemma patch_mul (φ : ∀ g : G, ↥(C ⊓ conjSub g B) →* L) {g : G} {c d : C}
    (hc : (c : G) ∈ conjSub g B) (hd : (d : G) ∈ conjSub g B) :
    patch φ g (c*d) = patch φ g c * patch φ g d := by
  rw [patch_of_mem φ (c := c*d) ((conjSub g B).mul_mem hc hd),
    patch_of_mem φ hc, patch_of_mem φ hd]
  exact map_mul (φ g) (⟨_,c.property,hc⟩ : ↥(C ⊓ conjSub g B)) ⟨_,d.property,hd⟩

lemma extend (s : Adapted C B) (h : FreeOver B z)
    (φ : ∀ g : G, ↥(C ⊓ conjSub g B) →* L) (u : Y → G ⧸ C → L) :
    ∃ r : G → G ⧸ C → L, Crossed r ∧
      (∀ (b : B) x, r b x = patch φ (s.label x) (s.step b x)) ∧
      ∀ y x, r (z y) x = u y x := by
  apply Crossed.extend h
  intro b d x
  rw [Subgroup.coe_mul, step_mul, s.stable _ (B.inv_mem b.property)]
  apply patch_mul _ (s.step_mem b x)
  have hh := s.step_mem d ((b : G)⁻¹ • x)
  rw [s.stable _ (B.inv_mem b.property)] at hh
  exact hh

end Adapted

namespace FreeOver

/-- The extra clause controls every conjugate belonging to a different
double coset from the identity. -/
theorem retract (h : FreeOver B z) (C : Subgroup G) :
    ∃ r : C →* ↥(C ⊓ B),
      (∀ x : ↥(C ⊓ B), r ⟨_,x.property.1⟩ = x) ∧
      ∀ (g : G), (¬ ∃ u ∈ C, conjSub g B = conjSub u B) →
        ∀ c : C, (c : G) ∈ conjSub g B → r c = 1 := by
  classical
  obtain ⟨s⟩ := Adapted.exists_adapted C B
  let φ (g : G) : ↥(C ⊓ conjSub g B) →* ↥(C ⊓ B) :=
    if hg : g = 1 then Subgroup.inclusion (by rw [hg,conjSub_one]) else 1
  obtain ⟨r,hr,hb,_⟩ := s.extend h φ (fun _ _ => 1)
  refine ⟨Crossed.restrict r hr,?_,?_⟩
  · intro x
    let c : C := ⟨_,x.property.1⟩
    let b : B := ⟨_,x.property.2⟩
    change r b (origin C) = x
    rw [hb, s.baseLabel, show s.step (b : G) (origin C) = c from s.step_origin c]
    have hm : (c : G) ∈ conjSub 1 B := by rw [conjSub_one]; exact x.property.2
    rw [Adapted.patch_of_mem φ hm]
    dsimp only [φ]
    rw [dite_eq_left rfl]
    rfl
  · intro g hg c hc
    let b : B := ⟨g⁻¹ * (c : G) * g,hc⟩
    have he : g * (b : G) * g⁻¹ = (c : G) := by
      change g * (g⁻¹ * (c : G) * g) * g⁻¹ = _
      group
    have hl : s.label (g⁻¹ • origin C) ≠ 1 := fun he => hg (s.base_orbit g he)
    have ht : r b (g⁻¹ • origin C) = 1 := by
      rw [hb, Adapted.patch_of_mem φ (s.step_mem b _)]
      dsimp only [φ]
      rw [dite_eq_right hl]
      rfl
    have hv := Crossed.restrict_conj r hr ht (he.symm ▸ c.property)
    exact (congrArg (Crossed.restrict r hr) (Subtype.ext he.symm)).trans hv

/-- A splitting of a free presentation of C assembled from splittings
of its restrictions to the intersections. -/
theorem subgroup_free (h : FreeOver B z) (C : Subgroup G)
    (hf : ∀ g, IsFreeGroup ↥(C ⊓ conjSub g B)) : IsFreeGroup C := by
  obtain ⟨s⟩ := Adapted.exists_adapted C B
  let π : FreeGroup C →* C := FreeGroup.lift id
  have hπ : Function.Surjective π := fun c => ⟨FreeGroup.of c,FreeGroup.lift_apply_of⟩
  have liftable (g : G) :
      ∃ f : ↥(C ⊓ conjSub g B) →* FreeGroup C, π.comp f = Subgroup.inclusion inf_le_left := by
    have := hf g
    exact free_lift π hπ _
  choose φ hφ using liftable
  obtain ⟨r,hr,hb,hu⟩ := s.extend h φ (fun y x => FreeGroup.of (s.step (z y) x))
  have hr' : Crossed (fun g x => π (r g x)) := by
    intro g k x
    dsimp only
    rw [hr, map_mul]
  have he : (fun g x => π (r g x)) = s.step := by
    apply Crossed.unique h hr' s.step_mul
    · intro b x
      rw [hb, Adapted.patch_of_mem φ (s.step_mem b x)]
      exact DFunLike.congr_fun (hφ (s.label x)) ⟨_,(s.step _ _).property,s.step_mem b x⟩
    · intro y x
      rw [hu]
      exact FreeGroup.lift_apply_of
  apply free_of_injection (Crossed.restrict r hr)
  apply Function.LeftInverse.injective (g := π)
  intro c
  exact (congrFun (congrFun he (c : G)) (origin C)).trans (s.step_origin c)

end FreeOver
end TwoLink.Algebra
