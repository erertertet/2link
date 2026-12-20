module

public import TwoLink.External.MorseCancelData
public import TwoLink.External.MorseOrderMotion

/-!
# Reading the actual coordinates of a three-dimensional stage
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
  {f : X → ℝ} {a b : ℝ}

open Hyperbola SurgerySpace
namespace Stage

variable {k l : ℕ} (T : Stage f k l) {y : X}

def chart : PartialDiffeomorph (𝓡 3) 𝓘(ℝ,E k × E l) X (E k × E l) ∞ := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  exact N.e

lemma chart_mem : T.x ∈ T.chart.source := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  exact N.mem

lemma chart_zero : T.chart T.x = 0 := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  exact N.zero

lemma chart_height (hy : y ∈ T.chart.source) :
    height (T.chart y) = f y - f T.x := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  exact N.chart_height hy

lemma inv_height {z : E k × E l} (hz : z ∈ T.chart.target) :
    f (T.chart.symm z) = f T.x + height z := by
  rw [← sub_eq_iff_eq_add']
  have he := T.chart_height (T.chart.map_target hz)
  erw [T.chart.right_inv hz] at he
  exact he.symm

lemma fits : block k l T.d ⊆ T.chart.target := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  exact P.fits.2

lemma chart_smooth (hy : y ∈ T.chart.source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ,E k × E l) ∞ T.chart y :=
  T.chart.contMDiffOn_toFun.contMDiffAt (T.chart.open_source.mem_nhds hy)

lemma inv_smooth {z : E k × E l} (hz : z ∈ T.chart.target) :
    ContMDiffAt 𝓘(ℝ,E k × E l) (𝓡 3) ∞ T.chart.symm z :=
  T.chart.symm.contMDiffOn_toFun.contMDiffAt (T.chart.open_target.mem_nhds hz)

lemma lower_read (z : X) : T.crossing.lower.read z = T.chart z := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

lemma upper_read (z : X) : T.crossing.upper.read z = (T.chart z).swap := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

lemma lower_draw (z : E k × E l) : T.crossing.lower.draw z = T.chart.symm z := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

lemma upper_draw (z : E l × E k) : T.crossing.upper.draw z = T.chart.symm z.swap := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

lemma chart_ext : y ∈ T.chart.source ↔ y ∈ T.N.e.source := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

lemma chart_width (z : X) : width (T.chart z) = width (T.N.e z) := by
  rcases T with ⟨x,N,rfl,rfl,d,A,B,P⟩
  rfl

lemma outside : y ∉ T.N.exterior T.d ↔ y ∈ T.chart.source ∧ width (T.chart y) < T.d^2 :=
  T.N.outside_iff.trans (and_congr T.chart_ext.symm (by rw [T.chart_width]))

def box : Set X := T.chart.symm '' block k l T.d

lemma box_compact : IsCompact T.box :=
  (block_compact _ _ T.positive).image_of_continuousOn
    (T.chart.symm.contMDiffOn_toFun.continuousOn.mono T.fits)

lemma box_source : T.box ⊆ T.chart.source := by
  rintro _ ⟨z,hz,rfl⟩
  exact T.chart.map_target (T.fits hz)

lemma in_box (hy : y ∈ T.chart.source) (hh : |f y-f T.x| ≤ 2*T.d)
    (hw : width (T.chart y) ≤ T.d^2) : y ∈ T.box :=
  ⟨T.chart y,⟨by rwa [T.chart_height hy],hw⟩,T.chart.left_inv hy⟩

end Stage
end TwoLink.External.Morse
