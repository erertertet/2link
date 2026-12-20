module

public import TwoLink.External.Glue
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Puncturing fillings in concentric ball coordinates

The same filling gives both halves, by using radius or one minus radius
as the cylinder coordinate. The input in round position only constrains
the filling near and outside the sphere of radius 1/2. Inside that sphere
the formula for polar coordinates need not define an immersion.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Polar

open Manifold
open scoped Manifold ContDiff unitInterval Topology

variable {m : ℕ} {L U : TwoLink m}

/-- The radial parameter equals time on the upper half, and runs
backwards on the lower half. -/
def radius (lower : Bool) (t : I) : I := if lower then σ t else t

variable (b : Bool)

@[simp] lemma twice (t : I) : radius b (radius b t) = t := by cases b <;> simp [radius]
@[simp] lemma center : radius b midpoint = midpoint := by
  cases b
  · rfl
  · exact unitInterval.symm_half

lemma radius_continuous : Continuous (radius b) := by
  cases b
  · exact continuous_id
  · exact unitInterval.symmHomeomorph.continuous

def radial {n : ℕ} (p : Sphere n × I) : E (n+1) :=
  (radius b p.2 : ℝ) • p.1.val

lemma norm_radial {n : ℕ} (p : Sphere n × I) : ‖radial b p‖ = (radius b p.2 : ℝ) := by
  simp [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radius b p.2).property.1]

lemma mem {n : ℕ} (p : Sphere n × I) : radial b p ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_radial]
  exact (radius b p.2).property.2

lemma inj {n : ℕ} {p q : Sphere n × I} (h : 0 < radius b p.2)
    (he : radial b p = radial b q) : p = q := by
  have ht : radius b p.2 = radius b q.2 := Subtype.ext
    ((norm_radial b p).symm.trans ((congrArg norm he).trans (norm_radial b q)))
  have ht' : p.2 = q.2 := Function.Involutive.injective (twice b) ht
  rw [radial,radial,← ht] at he
  exact Prod.ext (Subtype.ext (smul_right_injective _ (ne_of_gt
    (show 0 < (radius b p.2 : ℝ) from h)) he)) ht'

variable {n : ℕ}

theorem inhabited (n : ℕ) : Nonempty (Sphere n × I) := by
  have : Nonempty (Sphere n) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  infer_instance

/-- The value at zero or outside the unit ball is immaterial. -/
def decode {n : ℕ} : E (n+1) → Sphere n × I := by
  have := inhabited n
  exact Function.invFun (radial b (n := n))

lemma right {y : E (n+1)} (hy : 0 < ‖y‖) (hu : ‖y‖ ≤ 1) :
    radial b (decode b y) = y := by
  have := inhabited n
  apply Function.invFun_eq
  let x : Sphere n := ⟨‖y‖⁻¹ • y,by
    simp [norm_smul, hy.ne']⟩
  refine ⟨(x,radius b ⟨‖y‖,hy.le,hu⟩),?_⟩
  simp only [radial,twice,x,smul_inv_smul₀ hy.ne']

lemma left (p : Sphere n × I) (h : 0 < radius b p.2) : decode b (radial b p) = p := by
  symm
  apply inj b h
  apply Eq.symm
  apply right <;> rw [norm_radial]
  · exact h
  · exact (radius b p.2).property.2

/-- The radial change of coordinates for a single Euclidean map. -/
def cylinder (d : E 3 → E 5) (p : Sphere 2 × I) := decode (n := 4) b (d (radial b p))

/-- The remaining local differential-topology implication is confined
to the interior of the two cylinders. It involves no link data. -/
def PolarImmersion : Prop :=
  ∀ (lower : Bool) (d : E 3 → E 5) (p : Sphere 2 × I),
    let x := radial lower p
    0 < radius lower p.2 → radius lower p.2 < 1 →
    0 < ‖d x‖ → ‖d x‖ < 1 → (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ d z) → Function.Injective (fderiv ℝ d x) →
    IsImmersionAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ (cylinder lower d) p

/-- The normalized inner collar is two-sided. Away from the inner ball
the disk may bend arbitrarily while remaining outside that ball. -/
structure Round (L U : TwoLink m) extends SliceDisks L where
  outside : ∀ i x, (midpoint : ℝ) < ‖x‖ → ‖x‖ ≤ 1 → (midpoint : ℝ) < ‖disk i x‖
  seam : ∀ᶠ r : ℝ in 𝓝 (midpoint : ℝ), ∀ i (x : Sphere 2),
    disk i (r • x.val) = r • (U.component i x).val

namespace Round

variable (D : Round L U)

lemma disk_norm_le (i : Fin m) (x : Sphere 2 × I) :
    ‖D.disk i (radial b x)‖ ≤ 1 := by
  rcases lt_or_eq_of_le (show (radius b x.2 : ℝ) ≤ 1 from (radius b x.2).property.2) with h|h
  · have hi := D.inside i (show radial b x ∈ Metric.ball 0 1 by
      rw [Metric.mem_ball,dist_zero_right,norm_radial]; exact h)
    exact (by simpa [Metric.mem_ball] using hi : ‖D.disk i (radial b x)‖ < 1).le
  simp only [radial,h,one_smul,D.toSliceDisks.boundary]
  simp

lemma lower_bound (i : Fin m) (x : Sphere 2 × I) (h : midpoint < radius b x.2) :
    (midpoint : ℝ) < ‖D.disk i (radial b x)‖ := by
  apply D.outside <;> rw [norm_radial]
  · exact h
  · exact (radius b x.2).property.2

lemma decode_disk (i : Fin m) (x : Sphere 2 × I) (h : midpoint < radius b x.2) :
    radial b (cylinder b (D.disk i) x) = D.disk i (radial b x) :=
  right b (lt_trans (show (0 : ℝ) < midpoint by norm_num [midpoint]) (D.lower_bound b i x h))
    (D.disk_norm_le b i x)

lemma injective (i j : Fin m) (x y : Sphere 2 × I)
    (hx : midpoint < radius b x.2) (hy : midpoint < radius b y.2)
    (he : cylinder b (D.disk i) x = cylinder b (D.disk j) y) : i = j ∧ x = y := by
  have h : D.disk i (radial b x) = D.disk j (radial b y) :=
    (D.decode_disk b i x hx).symm.trans ((congrArg (radial b) he).trans (D.decode_disk b j y hy))
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (D.disjoint hn) ⟨_,mem b x,h⟩ ⟨_,mem b y,rfl⟩
  subst j
  exact ⟨rfl,inj b (midpoint_pos.trans hx) (D.inj i (mem b x) (mem b y) h)⟩

lemma inside_shell (i : Fin m) (x : Sphere 2 × I)
    (hx : midpoint < radius b x.2) (hy : radius b x.2 < 1) :
    midpoint < radius b (cylinder b (D.disk i) x).2 ∧
      radius b (cylinder b (D.disk i) x).2 < 1 := by
  have hi := D.inside i (show radial b x ∈ Metric.ball 0 1 by
    rw [Metric.mem_ball,dist_zero_right,norm_radial]; exact hy)
  have eq := (norm_radial b (cylinder b (D.disk i) x)).symm.trans
    (congrArg norm (D.decode_disk b i x hx))
  change (midpoint : ℝ) < (radius b _ : ℝ) ∧ (radius b _ : ℝ) < 1
  rw [eq]
  exact ⟨D.lower_bound b i x hx,by simpa [Metric.mem_ball] using hi⟩

lemma at_collar (i : Fin m) (K : TwoLink m) (t : I)
    (h : 0 < radius b t)
    (hc : ∀ᶠ r : I in 𝓝 (radius b t), ∀ y : Sphere 2,
      D.disk i ((r : ℝ) • y.val) = (r : ℝ) • (K.component i y).val)
    (x : Sphere 2) :
    cylinder b (D.disk i) =ᶠ[𝓝 (x,t)] Prod.map (K.component i) id := by
  have ct : ContinuousAt (fun p : Sphere 2 × I => radius b p.2) (x,t) :=
    ((radius_continuous b).comp continuous_snd).continuousAt
  filter_upwards [ct.eventually (hc.and (lt_mem_nhds h))] with p hp
  exact (congrArg (decode (n := 4) b) (hp.1 p.1)).trans (left b (K.component i p.1,p.2) hp.2)

lemma outer (i : Fin m) (x : Sphere 2) :
    cylinder b (D.disk i) =ᶠ[𝓝 (x,radius b 1)] Prod.map (L.component i) id := by
  obtain ⟨a,_,ha,h⟩ := D.collar
  apply D.at_collar b i L _ (by simp) _ x
  rw [twice]
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (lt_mem_nhds (show a < ((1 : I) : ℝ) from ha))] with r hr
  exact fun y => h i y r ⟨hr.le,r.property.2⟩

lemma inner (i : Fin m) (x : Sphere 2) :
    cylinder b (D.disk i) =ᶠ[𝓝 (x,midpoint)] Prod.map (U.component i) id := by
  apply D.at_collar b i U _ (by simpa using midpoint_pos) _ x
  rw [center]
  exact (continuous_subtypeVal.continuousAt.eventually D.seam).mono fun _ h => h i

lemma cylinder_immersion (hi : PolarImmersion) (i : Fin m) (x : Sphere 2 × I)
    (hx : midpoint < radius b x.2) :
    IsImmersionAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ (cylinder b (D.disk i)) x := by
  rcases lt_or_eq_of_le (show radius b x.2 ≤ 1 from (radius b x.2).property.2) with h|h
  · have hu := D.inside i (show radial b x ∈ Metric.ball 0 1 by
      rw [Metric.mem_ball,dist_zero_right,norm_radial]; exact h)
    have ho : radial b x ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball,dist_zero_right,norm_radial]; exact h
    exact hi b _ x (midpoint_pos.trans hx) h
      (lt_trans (show (0 : ℝ) < midpoint by norm_num [midpoint]) (D.lower_bound b i x hx))
      (by simpa [Metric.mem_ball] using hu)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ho)
        (fun z hz => D.smooth i z (Metric.ball_subset_closedBall hz)))
      (D.toSliceDisks.immersion i _ (mem b x))
  · have hx' : x = (x.1, radius b 1) := Prod.ext rfl (by rw [← h, twice])
    rw [hx']
    have he : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞
        (Prod.map (L.component i) (id : I → I)) :=
      (L.smoothEmbedding i).prodMap IsSmoothEmbedding.id
    exact (he.isImmersion.isImmersionAt _).congr_of_eventuallyEq (D.outer b i x.1).symm

/-- Cut one family of disks in round position in either time direction. -/
def half (hi : PolarImmersion) (r : I → I → Prop)
    (hr : ∀ s t, r s t ↔ radius b t < radius b s) : Half L U (radius b 1) r where
  map i := cylinder b (D.disk i)
  immersion i p hp := D.cylinder_immersion b hi i p (by simpa [hr] using hp)
  inj i j p q hp hq := D.injective b i j p q (by simpa [hr] using hp) (by simpa [hr] using hq)
  boundary i x := (D.outer b i x).eq_of_nhds
  interior i x t ht ht' := by
    have hs := D.inside_shell b i (x,t) (by simpa [hr] using ht') (by simpa [hr] using ht)
    simpa only [hr,twice,center] using And.intro hs.2 hs.1
  collar := D.inner b

include D in
theorem both (hi : PolarImmersion) :
    Nonempty (LowerHalf L U) ∧ Nonempty (UpperHalf L U) := by
  have hl := D.half true hi (· < ·) (fun _ _ => unitInterval.symm_lt_symm.symm)
  rw [show radius true 1 = 0 from unitInterval.symm_one] at hl
  exact ⟨⟨hl⟩,⟨D.half false hi (· > ·) (fun _ _ => Iff.rfl)⟩⟩

end Round

/-- Remaining geometric input for the concentric ball construction. -/
def RoundPosition : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∃ U : TwoLink n, ∀ L : TwoLink n, SliceDisks L → Nonempty (Round L U)

theorem puncture (h : RoundPosition) (hi : PolarImmersion) : Puncture := by
  intro n hn
  obtain ⟨K,hK⟩ := h n hn
  refine ⟨K,fun L d => ?_⟩
  obtain ⟨D⟩ := hK L d
  exact D.both hi

theorem punctureAndGlue (h : RoundPosition) (hi : PolarImmersion) : PunctureAndGlue :=
  punctureAndGlue_of_puncture (puncture h hi)

end TwoLink.External.Polar
