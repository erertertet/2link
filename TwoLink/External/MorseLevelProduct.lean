module

public import TwoLink.External.MorseLevel
public import TwoLink.External.MorseFlow
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Regular levels and their intervening product

The forward and reverse maps on levels are smooth by the universal
property of the level inclusion. Using a variable target height gives
a homeomorphism of the product with the whole closed band.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Level

open scoped ContDiff Topology Manifold
open Set Filter Manifold Topology Function

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a b c d : ℝ} (A : Level n f c) (B : Level n f d)
  (T : Trivialization (n+1) f a b)

lemma level_mem (hc : c ∈ Icc a b) (x : A.Space) : f (A.incl x) ∈ Icc a b := by
  rwa [A.height]

lemma forward_mem (hd : d ∈ Icc a b) (x : A.Space) : f (A.incl x) + (d-c) ∈ Icc a b := by
  rwa [A.height,add_sub_cancel]

lemma reverse_mem (hc : c ∈ Icc a b) (x : B.Space) : f (B.incl x) - (d-c) ∈ Icc a b := by
  rwa [B.height,sub_sub_cancel]

def toLevel (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (x : A.Space) : B.Space :=
  B.point (T.go (A.incl x,d-c)) (by
    rw [T.go_height (A.level_mem hc x) (A.forward_mem hd x),A.height,add_sub_cancel])

def fromLevel (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (x : B.Space) : A.Space :=
  A.point (T.back (B.incl x,d-c)) (by
    rw [T.back_height (B.level_mem hd x) (B.reverse_mem hc x),B.height,sub_sub_cancel])

def productEquiv (hc : c ∈ Icc a b) :
    A.Space × Icc a b ≃ (f ⁻¹' Icc a b : Set X) where
  toFun z := ⟨T.go (A.incl z.1,z.2.val-c),by
    rw [mem_preimage,T.go_height (A.level_mem hc z.1) (A.forward_mem z.2.property z.1),
      A.height,add_sub_cancel]
    exact z.2.property⟩
  invFun y := (A.point (T.back (y.val,f y.val-c)) (by
      rw [T.back_height y.property (by rwa [sub_sub_cancel]),sub_sub_cancel]),
    ⟨f y.val,y.property⟩)
  left_inv z := by
    have he : f (T.go (A.incl z.1,z.2.val-c)) = z.2.val := by
      rw [T.go_height (A.level_mem hc z.1) (A.forward_mem z.2.property z.1),A.height,add_sub_cancel]
    apply Prod.ext (A.injective ?_) (Subtype.ext he)
    change T.back (_,f (T.go (A.incl z.1,z.2.val-c))-c) = _
    rw [he,T.back_go (A.level_mem hc z.1) (A.forward_mem z.2.property z.1)]
  right_inv y := Subtype.ext (T.go_back y.property (by rw [sub_sub_cancel]; exact hc))

def bandHomeomorph (hc : c ∈ Icc a b) :
    A.Space × Icc a b ≃ₜ (f ⁻¹' Icc a b : Set X) where
  toEquiv := A.productEquiv T hc
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
    exact (T.go_smooth (A.level_mem hc z.1) (A.forward_mem z.2.property z.1)).continuousAt.comp
      (f := fun w : A.Space × Icc a b => (A.incl w.1,w.2.val-c)) (x := z)
      ((A.continuous.continuousAt.comp continuousAt_fst).prodMk
        ((continuous_subtypeVal.continuousAt.comp continuousAt_snd).sub continuousAt_const))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply A.incl_embedding.isInducing.continuous_iff.mpr
      apply continuous_iff_continuousAt.mpr
      intro y
      have ht : f y.val - (f y.val-c) ∈ Icc a b := by rwa [sub_sub_cancel]
      exact (T.back_smooth y.property ht).continuousAt.comp
        (f := fun w : (f ⁻¹' Icc a b : Set X) => (w.val,f w.val-c)) (x := y)
        (continuous_subtypeVal.continuousAt.prodMk
         ((A.smooth.continuous.continuousAt.comp continuous_subtypeVal.continuousAt).sub
           continuousAt_const))
    exact (A.smooth.continuous.comp continuous_subtypeVal).subtype_mk _

variable [IsManifold (𝓡 (n+1)) ∞ X]

def transport (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    A.Space ≃ₘ⟮𝓡 n,𝓡 n⟯ B.Space where
  toFun := A.toLevel B T hc hd
  invFun := A.fromLevel B T hc hd
  left_inv x := A.injective (T.back_go (A.level_mem hc x) (A.forward_mem hd x))
  right_inv y := B.injective (T.go_back (B.level_mem hd y) (B.reverse_mem hc y))
  contMDiff_toFun x := B.lift_smooth (g := A.toLevel B T hc hd)
    ((T.go_smooth (A.level_mem hc x) (A.forward_mem hd x)).comp x
      (f := fun z => (A.incl z,d-c))
      ((A.incl_smooth x).prodMk contMDiffAt_const))
  contMDiff_invFun y := A.lift_smooth (g := A.fromLevel B T hc hd)
    ((T.back_smooth (B.level_mem hd y) (B.reverse_mem hc y)).comp y
      (f := fun z => (B.incl z,d-c))
      ((B.incl_smooth y).prodMk contMDiffAt_const))

end TwoLink.External.Morse.Level
