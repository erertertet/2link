module

public import TwoLink.External.HigherHurFaces
public import TwoLink.External.SingularClasses

/-!
# Detecting a based simplex by its integral homology class

A normalization moves a singular simplex into one with constant
boundary, fixes such simplices, and sends realizable boundaries to
realizable boundaries. Its values in the triangular group form a
cocycle. A based simplex whose class is zero consequently extends as
the initial face of a simplex with every other face constant.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Singular

variable {X : Type} [TopologicalSpace X] {y : X} {n : ℕ}

structure Normalization (n : ℕ) (y : X) where
  normalize : Simplex (n+1) X → Based n y
  fixed : ∀ a : Based n y, normalize a.simplex = a
  compatible : ∀ σ : Simplex (n+2) X,
    Based.realizable (fun i => normalize (face σ i))

namespace Based

def cycle (a : Based n y) : Cycles n X :=
  ⟨single a.simplex - single (0 : Based n y).simplex,by
    change d n (_ - _) = 0
    simp only [map_sub,d_single,on_face,sub_self]⟩

def cls (a : Based n y) : Ambient.H (n+1) X := classOf n a.cycle

def Caps (a : Based n y) : Prop :=
  ∃ τ : Simplex (n+2) X, face τ 0 = a.simplex ∧
    ∀ i : Fin (n+2), face τ i.succ = ContinuousMap.const _ y

theorem caps_of_null (a : Based n y) (h : (table n y).corner.tri.cl a = 0) : a.Caps := by
  have hr := ((table n y).corner_iff ..).mp ((table n y).corner.tri.cl_eq_zero.mp h)
  simp only [Table.pre_flat] at hr
  obtain ⟨τ,hτ⟩ := hr
  refine ⟨τ,hτ 0,fun i => ?_⟩
  rw [hτ,Table.pre_succ]
  rfl

theorem caps_of_zero (N : Normalization (n+1) y) (a : Based (n+1) y)
    (ha : a.cls = 0) : a.Caps := by
  let T := table (n+1) y
  let P := T.corner.tri
  let _ := P.group T.symmetry
  let score := lift (fun σ => P.cl (N.normalize σ))
  have hd : score.comp (d (n+2)) = 0 := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,d_single,map_sum,AddMonoidHom.zero_apply]
    simp only [score,map_zsmul,lift_single]
    exact T.alternating P.cl (fun _ _ _ h => P.relation.mp h) (N.compatible σ)
  obtain ⟨z,hz⟩ := (class_zero_iff a.cycle).mp ha
  have he : score a.cycle.val = 0 := by
    rw [← hz]
    exact DFunLike.congr_fun hd z
  apply a.caps_of_null
  change score (single a.simplex - single (0 : Based (n+1) y).simplex) = 0 at he
  simpa only [score,map_sub,lift_single,N.fixed,P.cl_zero,sub_zero] using he

end Based

end TwoLink.External.HigherHur
