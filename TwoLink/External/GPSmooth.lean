module

public import TwoLink.External.GPCover
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing a continuous sphere under an open constraint

In a target chart approximate the coordinate map on a closed patch by
a smooth vector-valued map. A smooth cutoff makes the new map smooth
on the patch core and preserves smoothness wherever it held before.
Finite iteration suffices by compactness.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {d : ℕ}

lemma approximate {K : Set (Sphere d)} (hc : IsClosed K) {f : Sphere d → E 5}
    (hf : ∀ x ∈ K, ContinuousAt f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Sphere d → E 5, ContMDiff (𝓡 d) (𝓡 5) ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < δ := by
  classical
  let t (x : Sphere d) := if x ∈ K then ball (f x) δ else univ
  have ht (x : Sphere d) : Convex ℝ (t x) := by
    unfold t
    split
    · exact convex_ball _ _
    · exact convex_univ
  have hl (x : Sphere d) : ∃ c : E 5, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨f x,?_⟩
    by_cases hx : x ∈ K
    · filter_upwards [(hf x hx).eventually (ball_mem_nhds _ hδ)] with y hy
      unfold t
      split
      · exact mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hy)
      · exact mem_univ _
    · filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
      unfold t
      rw [ite_eq_right hy]
      exact mem_univ _
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 d)
    (n := ⊤) ht hl
  refine ⟨g,g.contMDiff,fun x hx => ?_⟩
  simpa [t,hx,mem_ball,dist_eq_norm] using hg x

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]
  {f : C(Sphere d,Y)} {Ω : Set (Sphere d × Y)}

lemma patch_at (f : C(Sphere d,Y)) (x : Sphere d) :
    ∃ A : Patch Y d, x ∈ A.core ∧ Respects A.condition f := by
  have hx := (f.continuous.continuousAt (x := x)).preimage_mem_nhds
    ((target (f x)).open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hx
  have hi : {x} ⊆ interior (closedBall x r) :=
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr))
  obtain ⟨b,hb,hz,hb'⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 d)
    (n := ⊤) isClosed_singleton hi
  refine ⟨⟨f x,closedBall x r,isClosed_closedBall,b,b.contMDiff,hz,hb'⟩,?_,fun _ hy => hsub hy⟩
  exact hb.filter_mono (nhds_le_nhdsSet (mem_singleton x))

lemma finite_cover (f : C(Sphere d,Y)) :
    ∃ (J : Finset (Sphere d)) (A : J → Patch Y d), (∀ x, ∃ j, x ∈ (A j).core) ∧
      ∀ j, Respects (A j).condition f := by
  choose A hA h using patch_at f
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x).core)
    (fun x => (A x).open_core) (fun x _ => mem_iUnion.mpr ⟨x,hA x⟩)
  refine ⟨J,fun j => A j,fun x => ?_,fun j => h j⟩
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
  exact ⟨⟨j,hj⟩,hx⟩

variable [IsManifold (𝓡 5) ∞ Y]

theorem smooth_patch (ho : IsOpen Ω) (hΩ : Respects Ω f) (A : Patch Y d)
    (hc : Ω ⊆ A.condition) :
    ∃ g : C(Sphere d,Y), Deforms Ω f g ∧ ∀ x, (x ∈ A.core ∨ ContMDiffAt (𝓡 d) (𝓡 5) ∞ f x) →
      ContMDiffAt (𝓡 d) (𝓡 5) ∞ g x := by
  let e := target A.p
  have hs : MapsTo f A.K e.source := fun x hx => hc (hΩ x) hx
  obtain ⟨δ,hδ,hpert⟩ := perturb ho hΩ A.closed hs
  have hcoord (x) (hx : x ∈ A.K) : ContinuousAt (e ∘ f) x :=
    (e.continuousAt (hs hx)).comp f.continuous.continuousAt
  obtain ⟨q,hq,hclose⟩ := approximate A.closed hcoord hδ
  let u : Sphere d → E 5 := A.b • (q - e ∘ f)
  have hz (x) (hx : x ∉ A.K) : u x = 0 := by simp [u,A.zero x hx]
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ A.K
    · exact A.smooth.continuous.continuousAt.smul
        (hq.continuous.continuousAt.sub (hcoord x hx))
    · exact (continuousAt_const (y := (0 : E 5))).congr
        (eventually_of_mem (A.closed.isOpen_compl.mem_nhds hx) fun y hy => (hz y hy).symm)
  have hsmall (x : Sphere d) : ‖u x‖ < δ := by
    by_cases hx : x ∈ A.K
    · change ‖A.b x • (q x - (e ∘ f) x)‖ < δ
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (A.bound x).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (A.bound x).2) (hclose x hx)
    · rwa [hz x hx,norm_zero]
  obtain ⟨g,hd,h⟩ := hpert u hu hz hsmall
  refine ⟨g,hd,fun x hx => ?_⟩
  rcases hx with hx | hx
  · have hk : x ∈ A.K := by
      by_contra hn
      exact zero_ne_one ((A.zero x hn).symm.trans (A.in_core hx))
    apply smooth_of_chart (h.inside x (hs hk)).1
    apply (hq x).congr_of_eventuallyEq
    filter_upwards [h.equation (hs hk),show ∀ᶠ y in 𝓝 x, A.b y = 1 from hx] with y hy hy'
    exact hy.trans (by simp [u,hy'])
  · by_cases he : f x ∈ e.source
    · have hm := smooth_in_chart hx he
      exact smooth_of_chart (h.inside x he).1 ((hm.add
        ((A.smooth x).smul ((hq x).sub hm))).congr_of_eventuallyEq (h.equation he))
    · exact hx.congr_of_eventuallyEq (h.away x he)


variable {ι : Type}

lemma smooth_finite (ho : IsOpen Ω) (hΩ : Respects Ω f)
    (A : ι → Patch Y d) (hc : ∀ j, Ω ⊆ (A j).condition) (J : Finset ι) :
    ∃ g : C(Sphere d,Y), Deforms Ω f g ∧
      ∀ j ∈ J, ∀ x ∈ (A j).core, ContMDiffAt (𝓡 d) (𝓡 5) ∞ g x := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨f,.refl f hΩ,by simp⟩
  | @insert j J _ ih =>
    obtain ⟨g,hd,hg⟩ := ih
    obtain ⟨g',hd',hg'⟩ := smooth_patch ho (endpoint hd) (A j) (hc j)
    refine ⟨g',hd.trans hd',fun k hk x hx => hg' x ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact Or.inl hx
    · exact Or.inr (hg k h x hx)

theorem smooth_cover [Fintype ι] (ho : IsOpen Ω) (hΩ : Respects Ω f)
    (A : ι → Patch Y d) (hc : ∀ j, Ω ⊆ (A j).condition)
    (hcover : ∀ x, ∃ j, x ∈ (A j).core) :
    ∃ g : C(Sphere d,Y), Deforms Ω f g ∧ Smooth g := by
  obtain ⟨g,hd,hg⟩ := smooth_finite ho hΩ A hc .univ
  refine ⟨g,hd,fun x => ?_⟩
  obtain ⟨j,hj⟩ := hcover x
  exact hg j (Finset.mem_univ _) x hj

omit [IsManifold (𝓡 5) ∞ Y] [ChartedSpace (E 5) Y] in
lemma restrict_deformation {Ω' : Set (Sphere d × Y)} {g : C(Sphere d,Y)} (h : Ω' ⊆ Ω)
    (hd : Deforms Ω' f g) : Deforms Ω f g := by
  obtain ⟨H⟩ := hd
  exact ⟨⟨H.toHomotopy,fun t x => h (H.prop' t x)⟩⟩

/-- A continuous sphere of dimension at most two in a smooth five-manifold
is homotopic to a smooth embedding, with an arbitrary open constraint
on the graph preserved throughout. -/
theorem general_position_of_le [T2Space Y] (hdim : d ≤ 2) (ho : IsOpen Ω) (hΩ : Respects Ω f) :
    ∃ g : C(Sphere d,Y), Deforms Ω f g ∧ IsSmoothEmbedding (𝓡 d) (𝓡 5) ∞ g := by
  obtain ⟨J,A,hcover,hA⟩ := finite_cover f
  let Ω' := Ω ∩ ⋂ j : J, (A j).condition
  have ho' : IsOpen Ω' := ho.inter (isOpen_iInter_of_finite fun j => (A j).open_condition)
  have hv : Respects Ω' f := fun x => ⟨hΩ x,mem_iInter.mpr fun j => hA j x⟩
  have hc (j) : Ω' ⊆ (A j).condition :=
    inter_subset_right.trans (iInter_subset _ j)
  obtain ⟨g,hg,hs⟩ := smooth_cover ho' hv A hc hcover
  obtain ⟨k,hk,he⟩ := perturb_cover ho' (endpoint hg) hs A hc hcover hdim
  exact ⟨k,restrict_deformation inter_subset_left (hg.trans hk),he⟩


/-- General position for a two-sphere under an open graph constraint. -/
theorem general_position [T2Space Y] {Ω : Set (S × Y)} {f : C(S,Y)}
    (ho : IsOpen Ω) (hΩ : Respects Ω f) :
    ∃ g : C(S,Y), Deforms Ω f g ∧ IsSmoothEmbedding (𝓡 2) (𝓡 5) ∞ g :=
  general_position_of_le le_rfl ho hΩ

/-- General position for a circle under an open graph constraint. -/
theorem circle_position [T2Space Y] {Ω : Set (Sphere 1 × Y)} {f : C(Sphere 1,Y)}
    (ho : IsOpen Ω) (hΩ : Respects Ω f) :
    ∃ g : C(Sphere 1,Y), Deforms Ω f g ∧ IsSmoothEmbedding (𝓡 1) (𝓡 5) ∞ g :=
  general_position_of_le (by decide) ho hΩ

theorem circle_embedding [T2Space Y] (f : C(Sphere 1,Y)) :
    ∃ g : C(Sphere 1,Y), f.Homotopic g ∧ IsSmoothEmbedding (𝓡 1) (𝓡 5) ∞ g := by
  obtain ⟨g,⟨H⟩,he⟩ := circle_position isOpen_univ (f := f) (fun _ => mem_univ _)
  exact ⟨g,⟨H.toHomotopy⟩,he⟩

theorem sphere_embedding [T2Space Y] (f : C(Sphere 2,Y)) :
    ∃ g : C(Sphere 2,Y), f.Homotopic g ∧ IsSmoothEmbedding (𝓡 2) (𝓡 5) ∞ g := by
  obtain ⟨g,⟨H⟩,he⟩ := general_position isOpen_univ (f := f) (fun _ => mem_univ _)
  exact ⟨g,⟨H.toHomotopy⟩,he⟩

end TwoLink.External.GP
