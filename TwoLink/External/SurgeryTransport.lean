module

public import TwoLink.External.SurgeryPaths
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Representations and unbased surgery cores

A representation kills a map if every loop in the domain has trivial
image, for every path to the base point. This property is invariant
under a free homotopy, so changing a representative by general position
does not require a relative perturbation at the base point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open FundamentalGroup
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc trans_symm symm_trans refl_trans)
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {x y z : X} {P : Type} [Group P]

abbrev carry (p : Path x y) := fundamentalGroupMulEquivOfPath p

theorem carry_path (p : Path x y) (g : FundamentalGroup X x) :
    (carry p g).toPath = (pathClass p).symm.trans (g.toPath.trans (pathClass p)) := rfl

theorem carry_trans (p : Path x y) (q : Path y z) (g : FundamentalGroup X x) :
    carry (p.trans q) g = carry q (carry p g) := by
  suffices h : (carry (p.trans q) g).toPath = (carry q (carry p g)).toPath from
    congrArg fromPath h
  rw [carry_path,carry_path,carry_path,← Path.Homotopic.Quotient.mk_symm,Path.trans_symm]
  simp only [mk_trans,mk_symm,trans_assoc]

theorem carry_map (f : C(X,A)) (p : Path x y) (g : FundamentalGroup X x) :
    FundamentalGroup.map f y (carry p g) =
      carry (p.map f.continuous) (FundamentalGroup.map f x g) := by
  rcases g with ⟨⟨q⟩⟩
  change fromPath (pathClass ((p.symm.trans (q.trans p)).map f.continuous)) = _
  rw [Path.map_trans,Path.map_trans,← Path.map_symm]
  rfl

theorem carry_homotopy {f g : C(X,A)} (H : f.Homotopy g) (v : FundamentalGroup X x) :
    carry (H.evalAt x) (FundamentalGroup.map f x v) = FundamentalGroup.map g x v := by
  rcases v with ⟨⟨p⟩⟩
  have he := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  rw [mk_trans,mk_trans] at he
  change fromPath ((pathClass (H.evalAt x)).symm.trans
    ((pathClass (p.map f.continuous)).trans (pathClass (H.evalAt x)))) = _
  rw [he,← Path.Homotopic.Quotient.trans_assoc,symm_trans,refl_trans]
  rfl

theorem carry_one (φ : FundamentalGroup X y →* P) (p q : Path x y)
    (g : FundamentalGroup X x) (h : φ (carry p g) = 1) : φ (carry q g) = 1 := by
  let k := p.symm.trans q
  have he : carry k (carry p g) = carry q g := by
    rw [← carry_trans]
    have hp : pathClass (p.trans k) = pathClass q := by
      rw [show k = p.symm.trans q from rfl,mk_trans,mk_trans,mk_symm,
        ← Path.Homotopic.Quotient.trans_assoc,trans_symm,refl_trans]
    suffices h : (carry (p.trans k) g).toPath = (carry q g).toPath from congrArg fromPath h
    rw [carry_path,carry_path,hp]
  rw [← he]
  let c := fromPath (pathClass k)
  change φ ((c * carry p g) * c⁻¹) = 1
  rw [map_mul,map_mul,h,map_inv,mul_one,mul_inv_cancel]

def Kills (φ : FundamentalGroup X x →* P) (f : C(A,X)) : Prop :=
  ∀ (a : A) (p : Path (f a) x) (g : FundamentalGroup A a),
    φ (carry p (FundamentalGroup.map f a g)) = 1

namespace Kills

variable {φ : FundamentalGroup X x →* P} {f g : C(A,X)}

theorem of_point [PathConnectedSpace A] (d : A) (p : Path (f d) x)
    (h : ∀ v, φ (carry p (FundamentalGroup.map f d v)) = 1) : Kills φ f := by
  intro a q v
  let r := PathConnectedSpace.somePath a d
  have hv := h (carry r v)
  rw [carry_map,← carry_trans] at hv
  exact carry_one φ _ q _ hv

theorem homotopic (hf : Kills φ f) (H : f.Homotopic g) : Kills φ g := by
  obtain ⟨H⟩ := H
  intro a p v
  rw [← carry_homotopy H,← carry_trans]
  exact hf _ _ _

theorem precomp (hf : Kills φ f) (u : C(B,A)) : Kills φ (f.comp u) := by
  intro b p v
  rcases v with ⟨⟨v⟩⟩
  exact hf (u b) p (FundamentalGroup.map u b (fromPath (pathClass v)))

theorem pull {a : A} {i : C(A,X)} {h : C(B,A)}
    {ψ : FundamentalGroup X (i a) →* P} (hψ : Kills ψ (i.comp h)) :
    Kills (ψ.comp (FundamentalGroup.map i a)) h := by
  intro b p v
  rw [MonoidHom.comp_apply,carry_map]
  rcases v with ⟨⟨v⟩⟩
  exact hψ b (p.map i.continuous) (fromPath (pathClass v))

theorem push [PathConnectedSpace A] {a : A} {i : C(A,X)} {h : C(B,A)}
    {ψ : FundamentalGroup X (i a) →* P}
    (hψ : Kills (ψ.comp (FundamentalGroup.map i a)) h) :
    Kills ψ (i.comp h) := by
  intro b p v
  let q := PathConnectedSpace.somePath (h b) a
  have hv := hψ b q v
  rw [MonoidHom.comp_apply,carry_map] at hv
  rcases v with ⟨⟨v⟩⟩
  exact carry_one ψ (q.map i.continuous) p _ hv

theorem simple [SimplyConnectedSpace A] : Kills φ f := by
  intro a p g
  rw [Subsingleton.elim g 1,map_one,map_one,map_one]

end Kills
end TwoLink.External.SurgerySpace
