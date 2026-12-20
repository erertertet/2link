module

public import TwoLink.External.SingularCollarTube
public import TwoLink.External.SingularCapLift
public import TwoLink.External.SingularCapProduct
public import TwoLink.External.SingularCut
public import TwoLink.External.DiagLocal

/-!
# The integral meridian relation

Cap a shell class by the integral cocycle coming from a functional on
the cobordism. The end relation forces this cap to vanish in the exterior,
since both ends have zero second homology. Its meridian coordinate is
the value of the functional on the core. If this value is nonzero, the
parallel coordinate vanishes by pushing into the cobordism and evaluating
the same functional.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cap

open Product Cut
open Ambient (H H₂ Orientation₂ Cobordism)

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
  {i : C(U,X)} {t : C(S × Cut.E,X)} {l : C(S × S,U)}

def flip (l : C(S × S,U)) := l.comp (ContinuousMap.prodSwap : C(S × S,S × S))

lemma meridian_coordinate (hl : ∀ p, i (l p) = t (p.1,p.2.val))
    (o : Orientation₂) (a : S) (g : H₂ X →+ ℤ)
    (hg : g (Ambient.push 2 (core t) (o 1)) ≠ 0)
    (y : H 2 (S × S)) (hy : Ambient.push 2 (flip l) y = 0) :
    Ambient.push 2 (meridian l a) (Ambient.push 2 (fst S S) y) = 0 := by
  let b := Ambient.push 2 (fst S S) y
  have h : Ambient.push 2 (fst S S) (y - Ambient.push 2 (horizontal a) b) = 0 := by
    rw [map_sub,← Ambient.push_comp]
    exact sub_eq_zero.mpr (Ambient.push_id 2 b).symm
  obtain ⟨v,hv⟩ := vertical_kernel a h
  have e := congrArg (Ambient.push 2 (flip l)) hv
  rw [map_sub,hy,← Ambient.push_comp 2 (horizontal a) (flip l),
    ← Ambient.push_comp 2 (vertical a) (flip l)] at e
  change 0 - Ambient.push 2 (meridian l a) b = Ambient.push 2 (parallel l a) v at e
  have he := congrArg (Ambient.push 2 i) e
  rw [map_sub,map_zero,meridian_zero a hl,sub_zero,parallel_core a hl] at he
  let k := o.symm v
  have hk : k • o 1 = v := by
    rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one,o.apply_symm_apply]
  have hk' := congrArg g he
  rw [map_zero,← hk,map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id] at hk'
  have hz := (mul_eq_zero.mp hk'.symm).resolve_right hg
  rw [hz,zero_zsmul] at hk
  rw [← hk,map_zero,zero_sub] at e
  exact neg_eq_zero.mp e

theorem annihilate (hl : ∀ p, i (l p) = t (p.1,p.2.val))
    (he : ∀ (u : Cocycle U) (z : H 4 (S × S)), act u 2 (Ambient.push 4 l z) = 0)
    (o : Orientation₂) (a : S) (g : H₂ X →+ ℤ) :
    g (Ambient.push 2 (core t) (o 1)) • Ambient.push 2 (meridian l a) (o 1) = 0 := by
  by_cases hg : g (Ambient.push 2 (core t) (o 1)) = 0
  · rw [hg,zero_zsmul]
  obtain ⟨u,hu⟩ := representative g
  obtain ⟨b,hb⟩ := represented (o 1)
  let v := (u.pull i).pull (flip l)
  have hv (p : S) : (v.pull (vertical p)).eval b = g (Ambient.push 2 (core t) (o 1)) := by
    change u.eval (push 2 i (push 2 (flip l) (push 2 (vertical p) b))) = _
    rw [← push_comp (flip l) (vertical p)]
    change u.eval (push 2 i (push 2 (parallel l p) b)) = _
    rw [hu _ _ ((hb.push _).push _),parallel_core p hl]
  have := Local.sphere_above (k:=3) (n:=2) (by decide)
  obtain ⟨w,hw⟩ := project_sphere v hb hv (o 1)
  have hz : Ambient.push 2 (flip l) (act v 2 w) = 0 := by
    rw [show v = (u.pull i).pull (flip l) from rfl,← act_natural,flip,Ambient.push_comp]
    exact he _ _
  rw [← map_zsmul,← hw]
  exact meridian_coordinate hl o a g hg _ hz

open Collar

variable {m : ℕ} {V : Cobordism (Sphere 4)} {L : Ambient.Link (Sphere 4) m}
  {F : V.Filling L} {s : F.Embedded} (T : Cobordism.Filling.Tube s)

theorem shell_cap (l : C(S × S,s.Punctured))
    (hl : ∀ p, (l p).val.val = T.map (p.1,p.2.val))
    (u : Cocycle s.Punctured) (z : H 4 (S × S)) : act u 2 (Ambient.push 4 l z) = 0 := by
  obtain ⟨x,y,h⟩ := shell_ends T l hl z
  have h0 : Subsingleton (H 2 (Sphere 4)) := External.Diag.sphere_low (by decide)
  rw [h,map_add,act_natural,act_natural,h0.elim (act _ _ x) 0,h0.elim (act _ _ y) 0,
    map_zero,map_zero,add_zero]

theorem free_step (l : C(S × S,s.Punctured))
    (hl : ∀ p, (l p).val.val = T.map (p.1,p.2.val))
    (o : Orientation₂) (a : S) (g : H₂ V.Space →+ ℤ) :
    g (s.cls o) • Ambient.push 2 (meridian l a) (o 1) = 0 := by
  let t : C(S × Cut.E,V.Space) :=
    ⟨fun z => ⟨T.map z,interior_subset (T.inside z)⟩,T.smooth.contMDiff.continuous.subtype_mk _⟩
  have hc : core t = F.inclusion.comp s.map := ContinuousMap.ext fun x => Subtype.ext (T.core x)
  have h : ∀ p, s.includeMap (l p) = t (p.1,p.2.val) := fun p => Subtype.ext (hl p)
  have e := annihilate h (shell_cap T l hl) o a g
  rw [hc] at e
  exact e

end TwoLink.Singular.Cap
