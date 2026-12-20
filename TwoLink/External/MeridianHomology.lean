module

public import TwoLink.External.MeridianCharacter
public import TwoLink.External.SingularCutOpen
import TwoLink.External.SingularLocalRadial

/-!
# Homology of a space with meridian disks attached

Every step is an open cover by the preceding stage and an open disk.
The connecting homomorphism in degree two has trivial image because
the first homology of the overlap injects into the old stage. In higher
degrees the overlap already has trivial homology. Thus vanishing in
any degree at least two passes from the base to the full attachment.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Function Singular SurgerySpace
open Ambient (H)

section MayerVietoris

variable {X U V W : Type} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace W] {n : ℕ} {f : C(U,X)} {g : C(V,X)}

theorem vanish_of_pair (P : OpenPair f g)
    (e : ContinuousMap.HomotopyEquiv W P.cover.W)
    (l : C(W,U)) (hl : ∀ w, f (l w) = (e.toFun w).val)
    (hi : Injective (Ambient.push n l)) [Subsingleton (H (n+1) U)]
    [Subsingleton (H (n+1) V)] : Subsingleton (H (n+1) X) := by
  have : Subsingleton (H (n+1) P.cover.U) := (induced _ P.toLeft).symm.injective.subsingleton
  have : Subsingleton (H (n+1) P.cover.V) := (induced _ P.toRight).symm.injective.subsingleton
  have h (x : H (n+1) X) : P.cover.δ n x = 0 := by
    have hz := ((P.cover.mem_range_δ (P.cover.δ n x)).mp ⟨x,rfl⟩).1
    obtain ⟨z,he⟩ := (induced n e).surjective (P.cover.δ n x)
    have hl' : P.cover.left.comp e.toFun = P.toLeft.toFun.comp l :=
      ContinuousMap.ext fun w => Subtype.ext (hl w).symm
    have hz' : Ambient.push n l z = 0 := by
      apply (induced n P.toLeft).injective
      rw [map_zero]
      change Ambient.push n P.toLeft.toFun (Ambient.push n l z) = _
      rw [← Ambient.push_comp,← hl',Ambient.push_comp]
      change Ambient.push n P.cover.left (induced n e z) = _
      rw [he,hz]
    have he' : z = 0 := hi (hz'.trans (map_zero _).symm)
    rw [← he,he',map_zero]
  exact ⟨fun x y => P.cover.δ_injective ((h x).trans (h y).symm)⟩

end MayerVietoris

variable {B : Type} [TopologicalSpace B] {m : ℕ} {a : Fin m → C(Sphere 1,B)}

namespace Stage

variable (D : Stage a)

theorem pair (i : Fin m) : OpenPair (D.left i) (D.right i) :=
  ⟨D.left_open i,D.right_open i,D.full i⟩

def overlapEquiv {i : Fin m} (hi : center a i ∉ D.U) :
    ContinuousMap.HomotopyEquiv Ring (D.pair i).cover.W :=
  (((D.left_open i).isEmbedding.comp (D.common_emb i)).toHomeomorph.trans
    (Homeomorph.setCongr (D.common_range hi))).toHomotopyEquiv

variable [PathConnectedSpace B] {x : B} {ν : Fin m → FundamentalGroup B x}
  (ha : ∀ i, RepresentsLoop (a i) (ν i)) (basis : Algebra.AbelianBasis ν)

include ha basis

theorem Built.common_inj {D : Stage a} (hD : D.Built)
    {i : Fin m} (hi : center a i ∉ D.U) (n : ℕ) :
    Injective (Ambient.push (n+1) (D.common i)) := by
  cases n with
  | zero =>
    obtain ⟨k⟩ := D.common_homotopy i
    rw [Ambient.push_homotopy _ k]
    intro u v he
    rw [Ambient.push_comp (f := angle),Ambient.push_comp (f := angle)] at he
    exact (induced 1 ringEquiv).injective (hD.attaching_inj ha basis hi he)
  | succ n =>
    have := Singular.Local.sphere_above (n := 1) (k := n+2) (by omega)
    have : Subsingleton (H (n+2) Ring) := (induced _ ringEquiv).injective.subsingleton
    exact fun _ _ _ => Subsingleton.elim _ _

theorem Built.vanish {D : Stage a} (hD : D.Built) (n : ℕ)
    [Subsingleton (H (n+2) B)] : Subsingleton (H (n+2) D.Space) := by
  induction hD with
  | start => exact (induced _ (equivalence a)).injective.subsingleton
  | @step D hD i hi ih =>
    have := interior_contractible
    have := contractible_homology (n+1) Interior
    exact vanish_of_pair (D.pair i) (D.overlapEquiv hi) (D.common i) (fun _ => rfl)
      (hD.common_inj ha basis hi n)

end Stage

theorem vanish [PathConnectedSpace B] (a : Fin m → C(Sphere 1,B)) (x : B)
    (ν : Fin m → FundamentalGroup B x) (ha : ∀ i, RepresentsLoop (a i) (ν i))
    (basis : Algebra.AbelianBasis ν) (n : ℕ) [Subsingleton (H (n+2) B)] :
    Subsingleton (H (n+2) (Y a)) := by
  obtain ⟨D,hD,h⟩ := Stage.whole a
  have := hD.vanish ha basis n
  exact (induced _ (D.wholeHomeo h).symm.toHomotopyEquiv).injective.subsingleton

end TwoLink.External.MeridianAttach
