module

public import TwoLink.External.SingularSimplex
public import TwoLink.External.Sphere

/-!
# Collapsing the boundary of a simplex to obtain a sphere

The logarithms of barycentric ratios parametrize the interior by
Euclidean space. Composing with inverse stereographic projection gives
a map to a punctured sphere. Compactness makes its extension across
the boundary continuous, and the resulting quotient has just one
nontrivial fiber.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Convexity Singular Set Topology
open scoped Classical

namespace SimplexSphere

variable {n : ℕ}

def inside (n : ℕ) : Set (Delta n) := {x | ∀ i, 0 < x.weights i}

lemma outside_iff (x : Delta n) :
    x ∉ inside n ↔ ∃ i, x.weights i = 0 := by
  simp only [inside,mem_ofPred_eq,not_forall,not_lt]
  exact exists_congr fun i => ⟨fun h => h.antisymm (x.weights_nonneg i),fun h => h.le⟩

lemma isOpen_inside (n : ℕ) : IsOpen (inside n) := by
  have h : inside n = ⋂ i, {x : Delta n | 0 < x.weights i} := by ext; simp [inside]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (StdSimplex.continuous_weights_apply ℝ i)

def weight (v : E n) : Fin (n + 1) → ℝ :=
  Fin.cases 1 (fun i => Real.exp (v i))

lemma weight_pos (v : E n) (i) : 0 < weight v i := by
  cases i using Fin.cases with
  | zero => exact zero_lt_one
  | succ j => exact Real.exp_pos _

def total (v : E n) := ∑ i, weight v i

lemma total_pos (v : E n) : 0 < total v :=
  Finset.sum_pos (fun i _ => weight_pos v i) Finset.univ_nonempty

def point (v : E n) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm (fun i => weight v i / total v)
  nonneg i := (div_pos (weight_pos v i) (total_pos v)).le
  total := by
    have h : (∑ i, weight v i / total v) = 1 := by
      rw [← Finset.sum_div]
      exact div_self (total_pos v).ne'
    simpa [Finsupp.sum_fintype] using h

lemma point_mem (v : E n) : point v ∈ inside n :=
  fun i => div_pos (weight_pos v i) (total_pos v)

lemma continuous_point : Continuous (point (n := n)) := by
  have hw (i : Fin (n + 1)) : Continuous fun v : E n => weight v i := by
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact (EuclideanSpace.proj j).continuous.rexp
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  exact continuous_pi fun i => (hw i).div
    (continuous_finsetSum _ (fun j _ => hw j)) (fun v => (total_pos v).ne')

def coord (x : Delta n) : E n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun i => Real.log (x.weights i.succ / x.weights 0))

lemma continuous_coord : ContinuousOn (coord (n := n)) (inside n) := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply ContinuousOn.log
  · exact (StdSimplex.continuous_weights_apply ℝ i.succ).continuousOn.div
      (StdSimplex.continuous_weights_apply ℝ 0).continuousOn (fun x hx => (hx 0).ne')
  · exact fun x hx => (div_pos (hx _) (hx _)).ne'

@[simp] lemma coord_point (v : E n) : coord (point v) = v := by
  ext i
  change Real.log ((Real.exp (v i) / total v) / (1 / total v)) = v i
  rw [div_div_div_cancel_right₀ (total_pos v).ne',div_one,Real.log_exp]

lemma point_coord {x : Delta n} (hx : x ∈ inside n) : point (coord x) = x := by
  have hw (i) : weight (coord x) i = x.weights i / x.weights 0 := by
    cases i using Fin.cases with
    | zero => exact (div_self (hx 0).ne').symm
    | succ i => exact Real.exp_log (div_pos (hx _) (hx _))
  have hs : ∑ i, x.weights i = 1 := by
    simp
  have ht : total (coord x) = 1 / x.weights 0 := by
    unfold total
    simp_rw [hw]
    rw [← Finset.sum_div,hs]
  apply StdSimplex.ext
  ext i
  change weight (coord x) i / total (coord x) = x.weights i
  rw [hw,ht,div_div_div_cancel_right₀ (hx 0).ne',div_one]

variable (p : Sphere n)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨finrank_euclideanSpace_fin⟩

def collapse (x : Delta n) : Sphere n :=
  if x ∈ inside n then (stereographic' n p).symm (coord x) else p

def inverse (y : Sphere n) := point (stereographic' n p y)

lemma away {x : Delta n} (hx : x ∈ inside n) : collapse p x ≠ p := by
  rw [collapse,ite_eq_left hx]
  have h := (stereographic' n p).map_target (x := coord x) (by simp)
  rw [stereographic'_source] at h
  exact h

lemma left {x : Delta n} (hx : x ∈ inside n) : inverse p (collapse p x) = x := by
  rw [collapse,ite_eq_left hx,inverse,(stereographic' n p).right_inv (by simp)]
  exact point_coord hx

lemma right {y : Sphere n} (hy : y ≠ p) : collapse p (inverse p y) = y := by
  rw [collapse,inverse,ite_eq_left (point_mem _),coord_point]
  exact (stereographic' n p).left_inv (by simpa using hy)

theorem continuous_collapse : Continuous (collapse p) := by
  have : T2Space (Delta n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply continuous_iff_isClosed.mpr
  intro s hs
  by_cases hp : p ∈ s
  · have ho : ContinuousOn (collapse p) (inside n) := by
      have e : Continuous (stereographic' n p).symm :=
        continuous_iff_continuousAt.mpr fun _ => (stereographic' n p).continuousAt_symm (by simp)
      exact (e.comp_continuousOn continuous_coord).congr
        (fun x hx => by rw [collapse,ite_eq_left hx]; rfl)
    apply isOpen_compl_iff.mp
    have eq : (collapse p ⁻¹' s)ᶜ = inside n ∩ collapse p ⁻¹' sᶜ := by
      ext x
      refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
      by_contra k
      exact h (show collapse p x ∈ s by rw [collapse,ite_eq_right k]; exact hp)
    rw [eq]
    exact ho.isOpen_inter_preimage (isOpen_inside n) hs.isOpen_compl
  have hne (x) (hx : x ∈ s) : x ≠ p := fun h => hp (h ▸ hx)
  have hs' : s ⊆ (stereographic' n p).source := by
    rw [stereographic'_source]
    exact fun x hx => hne x hx
  have hi : ContinuousOn (inverse p) s :=
    continuous_point.comp_continuousOn ((stereographic' n p).continuousOn.mono hs')
  have eq : collapse p ⁻¹' s = inverse p '' s := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ inside n := by
        by_contra h
        exact hne _ hx (by rw [collapse,ite_eq_right h])
      exact ⟨_,hx,left p hx'⟩
    · rintro ⟨y,hy,rfl⟩
      exact (show collapse p (inverse p y) ∈ s by rw [right p (hne y hy)]; exact hy)
  rw [eq]
  exact (hs.isCompact.image_of_continuousOn hi).isClosed


theorem quotient [NeZero n] : IsQuotientMap (collapse p) := by
  apply (continuous_collapse p).isClosedMap.isQuotientMap (continuous_collapse p)
  intro y
  by_cases hy : y = p
  · subst y
    have h : StdSimplex.single 0 ∉ inside n := by
      apply (outside_iff _).mpr
      let i : Fin n := ⟨0,NeZero.pos n⟩
      exact ⟨i.succ,by simp [StdSimplex.single]⟩
    exact ⟨_,show collapse p (StdSimplex.single 0) = p by rw [collapse,ite_eq_right h]⟩
  exact ⟨inverse p y,right p hy⟩

theorem factors {Y : Type} (y : Y) (σ : Delta n → Y)
    (h : ∀ x, (∃ i, x.weights i = 0) → σ x = y) :
    Function.FactorsThrough σ (collapse p) := by
  intro u v e
  by_cases hp : collapse p u = p
  · have hu : u ∉ inside n := fun k => away p k hp
    have hv : v ∉ inside n := fun k => away p k (e.symm.trans hp)
    exact (h u ((outside_iff u).mp hu)).trans (h v ((outside_iff v).mp hv)).symm
  have hu : u ∈ inside n := by
    by_contra k
    exact hp (by rw [collapse,ite_eq_right k])
  have hv : v ∈ inside n := by
    by_contra k
    exact hp (by rw [e,collapse,ite_eq_right k])
  exact congrArg σ ((left p hu).symm.trans ((congrArg (inverse p) e).trans (left p hv)))

end SimplexSphere

open SimplexSphere

def trianglePole : Sphere 2 :=
  Classical.choice ((NormedSpace.sphere_nonempty (x := (0 : E 3)) (r := 1)).mpr zero_le_one).coe_sort

def sphereTriangle : C(Delta 2,Sphere 2) :=
  ⟨collapse trianglePole,continuous_collapse _⟩

theorem sphereTriangle_const :
    ∃ y, ∀ x : Delta 2, (∃ i, x.weights i = 0) → sphereTriangle x = y := by
  refine ⟨trianglePole,fun x hx => ?_⟩
  change collapse _ x = _
  rw [collapse,ite_eq_right ((outside_iff _).mpr hx)]

theorem sphereTriangle_quotient : IsQuotientMap sphereTriangle := quotient trianglePole

theorem sphereTriangle_descend {Y : Type} [TopologicalSpace Y] (y : Y)
    (σ : C(Delta 2,Y)) (h : ∀ x, (∃ i, x.weights i = 0) → σ x = y) :
    ∃ g : C(Sphere 2,Y), g.comp sphereTriangle = σ :=
  ⟨_,sphereTriangle_quotient.lift_comp σ (factors trianglePole y σ h)⟩

end TwoLink.External
