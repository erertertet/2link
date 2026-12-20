module

public import TwoLink.External.MorseHandleSurgery
public import TwoLink.External.MorseHandleEnds
public import TwoLink.External.MorseLevelProduct

/-!
# A single three-dimensional Morse stage with its face tubes
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold SurgerySpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  {f : X → ℝ} {k l : ℕ}

/-- A specified normal chart and exterior product, retaining both horizontal faces. -/
structure Stage (f : X → ℝ) (k l : ℕ) where
  x : X
  N : Normal 3 f x
  neg : N.index = k
  pos : 3-N.index = l
  d : ℝ
  A : Level 2 f (f x-d)
  B : Level 2 f (f x+d)
  prod : N.ExteriorProduct d

namespace Stage

variable (S : Stage f k l)

lemma positive : 0 < S.d := S.prod.fits.1

include S in
lemma dimension : k+l = 3 := by
  have := S.N.le
  have := S.neg
  have := S.pos
  omega

def chartCrossing {x : X} {d : ℝ} (N : Normal 3 f x) (P : N.ExteriorProduct d)
    (A : Level 2 f (f x-d)) (B : Level 2 f (f x+d)) :
    Crossing N.index (3-N.index) A B (N.exterior d) := by
  have hp := P.fits.1
  have hs (y : X) : Tendsto (fun z : X => (z,2*d)) (𝓝 y) (𝓝 (y,2*d)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨N.lowerFace A P.fits,N.upperFace B P.fits,fun _ => rfl,fun _ => rfl,P.product,?_,?_⟩
  · intro y hy he
    have h : y ∈ N.wall d := ⟨hy,by rw [mem_preimage,he]; exact left_mem_Icc.mpr (by linarith)⟩
    exact (hs y).eventually (P.forward y h (2*d) (by constructor <;> linarith))
  intro y hy he
  have h : y ∈ N.wall d := ⟨hy,by rw [mem_preimage,he]; exact right_mem_Icc.mpr (by linarith)⟩
  exact (hs y).eventually (P.reverse y h (2*d) (by constructor <;> linarith))

def crossing : Crossing k l S.A S.B (S.N.exterior S.d) :=
  by
    rcases S with ⟨x,N,rfl,rfl,d,A,B,P⟩
    exact chartCrossing N P A B

lemma aligned : HEq S.crossing (chartCrossing S.N S.prod S.A S.B) := by
  rcases S with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

variable [IsManifold (𝓡 3) ∞ X]

def belt (S : Stage f 1 2) : Tube S.B.Space 1 0 := S.crossing.upper.tube

def attach (S : Stage f 2 1) : Tube S.A.Space 1 0 := S.crossing.lower.tube

lemma belt_smooth (S : Stage f 1 2) : S.belt.Smooth 2 := S.crossing.upper.tube_smooth

lemma attach_smooth (S : Stage f 2 1) : S.attach.Smooth 2 := S.crossing.lower.tube_smooth

end Stage
end TwoLink.External.Morse
