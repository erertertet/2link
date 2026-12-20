module

public import TwoLink.External.MorseHandle
public import TwoLink.External.MorseHandleFace

/-!
# The two end charts of a Morse handle

Use the original order of coordinates at the lower level and exchange
the two factors at the upper level. The two faces thus have opposite
indices. The exterior shifts agree with the explicit local formulas
as germs along both boundaries.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology Hyperbola

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a d : ℝ} {S : Set X} {x : X}

structure Crossing (k l : ℕ) (A : Level n f (a-d)) (B : Level n f (a+d))
    (S : Set X) where
  lower : Face k l A S d
  upper : Face l k B S d
  read_swap : ∀ y, lower.read y = (upper.read y).swap
  draw_swap : ∀ z, lower.draw z = upper.draw z.swap
  product : ProductOn (n+1) f S (a-d) (a+d)
  forward : ∀ y ∈ frontier S, f y = a-d →
    ∀ᶠ z in 𝓝 y, product.go (z,2*d) = lower.draw (slide (lower.read z) (2*d))
  reverse : ∀ y ∈ frontier S, f y = a+d →
    ∀ᶠ z in 𝓝 y, product.back (z,2*d) = lower.draw (slide (lower.read z) (-(2*d)))

namespace Normal

variable (N : Normal (n+1) f x)

lemma face_target {z : ModelSpace (n+1) N.index} (hd : N.Fits d)
    (hh : height z = -d ∨ height z = d) (hw : width z < d^2) : z ∈ N.e.target := by
  apply hd.2
  refine ⟨?_,hw.le⟩
  have := hd.1
  rcases hh with h|h <;> rw [h] <;> simp only [abs_neg,abs_of_pos this] <;> linarith

def lowerFace (A : Level n f (f x-d)) (hd : N.Fits d) :
    Face N.index (n+1-N.index) A (N.exterior d) d where
  pos := hd.1
  read := N.e
  draw := N.e.symm
  height_read y hy hs := by rw [N.chart_height (N.outside_iff.mp hs).1,hy]; ring
  width_read _ _ hs := (N.outside_iff.mp hs).2
  draw_read _ _ hs := N.e.left_inv (N.outside_iff.mp hs).1
  smooth_read _ _ hs := N.e.contMDiffOn_toFun.contMDiffAt
    (N.e.open_source.mem_nhds (N.outside_iff.mp hs).1)
  level z hh hw := by rw [N.inv_height (N.face_target hd (Or.inl hh) hw),hh,sub_eq_add_neg]
  inside z hh hw := by
    have hm := N.face_target hd (Or.inl hh) hw
    refine N.outside_iff.mpr ⟨N.e.map_target hm,?_⟩
    erw [N.e.right_inv hm]
    exact hw
  read_draw _ hh hw := N.e.right_inv (N.face_target hd (Or.inl hh) hw)
  smooth_draw _ hh hw := N.e.symm.contMDiffOn_toFun.contMDiffAt
    (N.e.open_target.mem_nhds (N.face_target hd (Or.inl hh) hw))
  closed := N.exterior_closed d

lemma swap_height {k l : ℕ} (z : E k × E l) : height z.swap = -height z := by
  simp [height]

lemma swap_width {k l : ℕ} (z : E k × E l) : width z.swap = width z := mul_comm _ _

lemma upper_target {z : E (n+1-N.index) × E N.index} (hd : N.Fits d)
    (hh : height z = -d) (hw : width z < d^2) : z.swap ∈ N.e.target :=
  N.face_target hd (Or.inr (by rw [swap_height,hh,neg_neg])) (by rwa [swap_width])

def upperFace (B : Level n f (f x+d)) (hd : N.Fits d) :
    Face (n+1-N.index) N.index B (N.exterior d) d where
  pos := hd.1
  read y := (N.e y).swap
  draw z := N.e.symm z.swap
  height_read y hy hs := by rw [swap_height,N.chart_height (N.outside_iff.mp hs).1,hy]; ring
  width_read _ _ hs := by rw [swap_width]; exact (N.outside_iff.mp hs).2
  draw_read y _ hs := N.e.left_inv (N.outside_iff.mp hs).1
  smooth_read y _ hs := (contDiffAt_snd.prodMk contDiffAt_fst).contMDiffAt.comp y
    (N.e.contMDiffOn_toFun.contMDiffAt (N.e.open_source.mem_nhds (N.outside_iff.mp hs).1))
  level z hh hw := by rw [N.inv_height (N.upper_target hd hh hw),swap_height,hh,neg_neg]
  inside z hh hw := by
    have hm := N.upper_target hd hh hw
    refine N.outside_iff.mpr ⟨N.e.map_target hm,?_⟩
    erw [N.e.right_inv hm]
    rwa [swap_width]
  read_draw z hh hw := congrArg Prod.swap (N.e.right_inv (N.upper_target hd hh hw))
  smooth_draw z hh hw := (N.e.symm.contMDiffOn_toFun.contMDiffAt
    (N.e.open_target.mem_nhds (N.upper_target hd hh hw))).comp z (contDiffAt_snd.prodMk contDiffAt_fst).contMDiffAt
  closed := N.exterior_closed d

theorem crossing {k l : ℕ} (P : N.ExteriorProduct d)
    (A : Level n f (f x-d)) (B : Level n f (f x+d))
    (hk : N.index = k) (hl : n+1-N.index = l) :
    Nonempty (Crossing k l A B (N.exterior d)) := by
  subst k l
  have hp := P.fits.1
  have hs (y : X) : Tendsto (fun z : X => (z,2*d)) (𝓝 y) (𝓝 (y,2*d)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨⟨N.lowerFace A P.fits,N.upperFace B P.fits,fun _ => rfl,fun _ => rfl,P.product,?_,?_⟩⟩
  · intro y hy he
    have h : y ∈ N.wall d := ⟨hy,by rw [mem_preimage,he]; exact left_mem_Icc.mpr (by linarith)⟩
    exact (hs y).eventually (P.forward y h (2*d) (by constructor <;> linarith))
  intro y hy he
  have h : y ∈ N.wall d := ⟨hy,by rw [mem_preimage,he]; exact right_mem_Icc.mpr (by linarith)⟩
  exact (hs y).eventually (P.reverse y h (2*d) (by constructor <;> linarith))

end Normal

end TwoLink.External.Morse
