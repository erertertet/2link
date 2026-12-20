module

public import TwoLink.External.MorseBand
public import TwoLink.External.MorseCancelChart
public import TwoLink.External.MorseMergePair

/-!
# Moving a complete handle chart across a band identification

The model block reaches twice the face distance. Retain that buffer
to keep the original face parametrizations, then reconstruct the
exterior product on the target manifold.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Band

open Set Filter Function Manifold Hyperbola
open scoped Topology ContDiff Manifold

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
    [TopologicalSpace Y] [ChartedSpace (E 3) Y]
    {f : X → ℝ} {g : Y → ℝ} {U : Set ℝ} (D : Band 2 f g U)
    {x : X} {d : ℝ} {k l : ℕ}

def normal (N : Normal 3 f x) (h : x ∈ D.e.source) : Normal 3 g (D.e x) where
  index := N.index
  le := N.le
  e := D.e.symm.trans N.e
  mem := ⟨D.e.map_source h,show D.e.symm (D.e x) ∈ N.e.source by
    erw [D.e.left_inv h]; exact N.mem⟩
  zero := by
    change N.e (D.e.symm (D.e x)) = _
    erw [D.e.left_inv h,N.zero]
  formula y hy := by
    change g y = g (D.e x) + ‖(N.e (D.e.symm y)).2‖^2 - ‖(N.e (D.e.symm y)).1‖^2
    rw [← D.back hy.1,D.value x h]
    exact N.formula _ hy.2

lemma normal_fits (N : Normal 3 f x) (h : x ∈ D.e.source) (hd : N.Fits d)
    (hs : Icc (f x-2*d) (f x+2*d) ⊆ U) : (D.normal N h).Fits d := by
  refine ⟨hd.1,fun v hv => ⟨hd.2 hv,?_⟩⟩
  apply D.source
  apply hs
  erw [N.inv_height (hd.2 hv)]
  have ht : |height v| ≤ 2*d := hv.1
  rw [sub_eq_add_neg]
  exact ⟨add_le_add_right (abs_le.mp ht).1 _,add_le_add_right (abs_le.mp ht).2 _⟩

lemma only (hg : Smooth 3 g) (hs : Icc (f x-d) (f x+d) ⊆ U)
    (hu : ∀ z, f z ∈ Icc (f x-d) (f x+d) → Critical 3 f z → z = x) :
    ∀ w, g w ∈ Icc (f x-d) (f x+d) → Critical 3 g w → w = D.e x := by
  intro w hw hc
  have ht := D.target w (hs hw)
  have he := hu (D.e.symm w) (by rwa [D.back ht]) ((D.reverse_critical hg ht).mpr hc)
  rw [← he]
  exact (D.e.right_inv ht).symm

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SecondCountableTopology Y]

theorem stage (A : Stage f k l) (hg : Smooth 3 g)
    (hs : Icc (f A.x-2*A.d) (f A.x+2*A.d) ⊆ U)
    (hk : IsCompact (g ⁻¹' Icc (f A.x-A.d) (f A.x+A.d)))
    (hu : ∀ z, f z ∈ Icc (f A.x-A.d) (f A.x+A.d) → Critical 3 f z → z = A.x) :
    ∃ A' : Stage g k l, A'.x = D.e A.x ∧ A'.d = A.d ∧ g A'.x = f A.x ∧
      A'.chart = D.e.symm.trans A.chart := by
  have hp := A.positive
  have hx := D.source A.x (hs ⟨by linarith,by linarith⟩)
  have he := D.value A.x hx
  have ht : Icc (f A.x-A.d) (f A.x+A.d) ⊆ U :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hs
  have hi := D.only hg ht hu
  have hf := D.normal_fits A.N hx A.prod.fits hs
  rw [← he] at hk hi
  obtain ⟨Q⟩ := (D.normal A.N hx).exterior_product hg hf hk hi
  let M : Stage g k l := ⟨_,D.normal A.N hx,A.neg,A.pos,A.d,Normal.lowerLevel hg hp hi,
    Normal.upperLevel hg hp hi,Q⟩
  refine ⟨M,rfl,rfl,he,?_⟩
  dsimp only [M]
  rcases A with ⟨x,N,rfl,rfl,d,L,R,P⟩
  rfl

end TwoLink.External.Morse.Band
