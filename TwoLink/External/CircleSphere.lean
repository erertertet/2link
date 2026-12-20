module

public import TwoLink.External.CircleHomotopy
public import TwoLink.External.ComplementNormal
public import Mathlib.Topology.TietzeExtension

/-!
# Triviality of circle cocycles on the four-sphere

Contract two closed subsets in stereographic charts. The sections on
those subsets differ by a circle-valued map on their common 3-sphere.
Lift the ratio through the exponential covering, extend the real lift,
then rotate the second section before gluing.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Filter Topology Metric
open scoped unitInterval Classical

namespace CircleAtlas

variable {X ι : Type} [TopologicalSpace X] (A : CircleAtlas X ι)

def On (s : Set X) : Prop :=
  ∃ b : ι → X → Circle,
    (∀ i, ContinuousOn (b i) (s ∩ A.U i)) ∧
    ∀ i j x, x ∈ s → x ∈ A.U i → x ∈ A.U j → A.g i j x * b j x = b i x

lemma of_section (s : Set X) (sec : A.Section (Subtype.val : s → X)) : A.On s := by
  obtain ⟨b,hb,h⟩ := sec
  let a := fun i => Function.extend (Subtype.val : s → X) (b i) 1
  have eq (i) (x : s) : a i x.val = b i x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨a,fun i => continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · let u : ↥(s ∩ A.U i) → s := fun x => ⟨x.val,x.property.1⟩
    have hu : Continuous u := continuous_subtypeVal.subtype_mk _
    have e : (s ∩ A.U i).domRestrict (a i) = (b i) ∘ u := funext fun x => eq i (u x)
    rw [e]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hb i (u x) x.property.2).comp hu.continuousAt
  · intro i j x hx hi hj
    have e := h i j ⟨x,hx⟩ hi hj
    rw [← eq,← eq] at e
    exact e

/-- Sections over two closed sets glue when their ratio extends from
the intersection to the ambient space. -/
lemma glue {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) (cov : ∀ x, x ∈ s ∨ x ∈ t)
    (left : A.On s) (right : A.On t)
    (extend : ∀ d : X → Circle, ContinuousOn d (s ∩ t) →
      ∃ f : C(X,Circle), EqOn f d (s ∩ t)) :
    ∃ b : ι → X → Circle, (∀ i, ContinuousOn (b i) (A.U i)) ∧
      ∀ i j x, x ∈ A.U i → x ∈ A.U j → A.g i j x * b j x = b i x := by
  obtain ⟨a,ha,ac⟩ := left
  obtain ⟨b,hb,bc⟩ := right
  choose idx hidx using A.cover
  let d (x : X) := a (idx x) x / b (idx x) x
  have eq {x} (hx : x ∈ s ∩ t) {i} (hi : x ∈ A.U i) : d x = a i x / b i x := by
    unfold d
    rw [← ac _ i x hx.1 (hidx _) hi,← bc _ i x hx.2 (hidx _) hi,mul_div_mul_left_eq_div]
  have hd : ContinuousOn d (s ∩ t) := by
    intro x hx
    obtain ⟨i,hi⟩ := A.cover x
    have hi' := (A.isOpen i).mem_nhds hi
    have h₁ : ContinuousWithinAt (a i) (s ∩ t) x :=
      (ha i x ⟨hx.1,hi⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
          (mem_nhdsWithin_of_mem_nhds hi'))
    have h₂ : ContinuousWithinAt (b i) (s ∩ t) x :=
      (hb i x ⟨hx.2,hi⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_right)
          (mem_nhdsWithin_of_mem_nhds hi'))
    refine (h₁.div' h₂).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hi'] with y hy hyi
    exact eq hy hyi
  obtain ⟨e,he⟩ := extend d hd
  let f := fun i => s.piecewise (a i) (fun x => b i x * e x)
  have ht' : closure sᶜ ⊆ t :=
    closure_minimal (fun x hx => (cov x).resolve_left hx) ht
  refine ⟨f,fun i => ?_,?_⟩
  · refine ContinuousOn.piecewise ?_ ?_ ?_
    · intro x hx
      have h : x ∈ s ∩ t := ⟨hs.frontier_subset hx.2,ht' (frontier_subset_closure (by rw [frontier_compl]; exact hx.2))⟩
      rw [he h,eq h hx.1,mul_div_cancel]
    · rw [hs.closure_eq, inter_comm]
      exact ha i
    · have hb' : ContinuousOn (b i) (A.U i ∩ closure sᶜ) :=
        (hb i).mono (fun _ h => ⟨ht' h.2,h.1⟩)
      exact hb'.mul e.continuous.continuousOn
  · intro i j x hi hj
    by_cases h : x ∈ s
    · simp only [f,piecewise_eq_of_mem _ _ _ h,ac i j x h hi hj]
    · simp only [f,piecewise_eq_of_notMem _ _ _ h,← mul_assoc,
        bc i j x ((cov x).resolve_left h) hi hj]

lemma extend_ratio [NormalSpace X] {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {u : Y → X}
    (hu : IsClosedEmbedding u) (d : X → Circle) (hd : ContinuousOn d (range u)) :
    ∃ e : C(X,Circle), EqOn e d (range u) := by
  let f : C(Y,Circle) := ⟨d ∘ u, hd.comp_continuous hu.continuous mem_range_self⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  obtain ⟨r,hr⟩ := Circle.exp_surjective (f p)
  obtain ⟨l,⟨_,hl⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f p r hr
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' hu l
  refine ⟨⟨Circle.exp ∘ g,Circle.exp.continuous.comp g.continuous⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  change Circle.exp ((g ∘ u) x) = f x
  rw [hg]
  exact congrFun hl x

lemma stereographic_section (A : CircleAtlas (Sphere 4) ι) (p : Sphere 4)
    (K : Set (Sphere 4)) (hk : IsCompact K) (hp : p ∉ K) : A.On K := by
  have : Fact (Module.finrank ℝ (E 5) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 4 p
  have h (x : K) : x.val ∈ e.source := by
    rw [show e.source = {p}ᶜ from stereographic'_source _]
    exact fun h => hp ((eq_of_mem_singleton h) ▸ x.property)
  let H (z : I × K) := e.symm ((z.1 : ℝ) • e z.2.val)
  have hc : Continuous H := by
    have hr : Continuous (fun x : K => e x.val) :=
      e.continuousOn.comp_continuous continuous_subtypeVal h
    exact e.symm.continuousOn.comp_continuous
      (continuous_fst.subtypeVal.smul (hr.comp continuous_snd)) (fun _ => by simp [e])
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  apply A.of_section
  have h₀ : (fun x => H (0,x)) = (fun _ => e.symm 0) := by funext x; simp [H]
  have h₁ : (fun x => H (1,x)) = (Subtype.val : K → Sphere 4) := by
    funext x
    simp only [H,show ((1:I):ℝ) = 1 from rfl,one_smul,e.left_inv (h x)]
  rw [← h₁]
  exact A.of_homotopy H hc (h₀.symm ▸ A.const (e.symm 0))

end CircleAtlas

theorem circleTriviality_four : CircleTriviality (Sphere 4) := by
  intro ι U ho hc g hg mul
  let A : CircleAtlas (Sphere 4) ι := ⟨U,ho,hc,g,hg,mul⟩
  obtain ⟨p⟩ := ((NormedSpace.sphere_nonempty (x := (0 : E 5)) (r := 1)).mpr zero_le_one).coe_sort
  have : Fact (Module.finrank ℝ (E 5) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 4 p
  have target : e.target = univ := stereographic'_target _
  have he : IsOpenEmbedding (e.symm : E 4 → Sphere 4) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_iff_continuousAt.mpr fun x => e.continuousAt_symm (by rw [target]; trivial)
    · have hi := e.symm.injOn
      rwa [show e.symm.source = univ from target,injOn_univ] at hi
    · exact fun s hs => e.symm.isOpen_image_of_subset_source hs
        (by rw [show e.symm.source = univ from target]; exact subset_univ _)
  let s := e.symm '' closedBall 0 1
  let t := (e.symm '' ball 0 1)ᶜ
  have hs : IsCompact s := (isCompact_closedBall _ _).image he.continuous
  have ht : IsClosed t := (he.isOpenMap _ isOpen_ball).isClosed_compl
  have cover (x) : x ∈ s ∨ x ∈ t := or_iff_not_imp_right.mpr fun h =>
    image_mono ball_subset_closedBall (Classical.not_not.mp h)
  refine A.glue hs.isClosed ht cover (A.stereographic_section p s hs ?_)
    (A.stereographic_section (e.symm 0) t ht.isCompact ?_) ?_
  · rintro ⟨z,_,hz⟩
    have h := e.map_target (x := z) (by rw [target]; trivial)
    rw [show e.source = {p}ᶜ from stereographic'_source _] at h
    exact h hz
  · exact fun h => h ⟨0,mem_ball_self zero_lt_one,rfl⟩
  let u : Sphere 3 → Sphere 4 := e.symm ∘ Subtype.val
  have hu : IsClosedEmbedding u :=
    (he.continuous.comp continuous_subtypeVal).isClosedEmbedding
      (he.injective.comp Subtype.val_injective)
  have eq : s ∩ t = range u := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h⟩
      have h' : y ∉ ball (0 : E 4) 1 := fun k => h ⟨y,k,rfl⟩
      exact ⟨⟨y,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy)
        (not_lt.mp (fun k => h' (mem_ball.mpr k))))⟩,rfl⟩
    rintro ⟨y,rfl⟩
    refine ⟨⟨y.val,sphere_subset_closedBall y.property,rfl⟩,?_⟩
    rintro ⟨z,hz,h⟩
    have hz' : z = y.val := he.injective h
    exact (mem_ball.mp hz).ne (hz' ▸ mem_sphere.mp y.property)
  have : SimplyConnectedSpace (Sphere 3) := simplyConnected_sphere (by decide)
  have : LocallyPathConnectedSpace (Sphere 3) :=
    ChartedSpace.locallyPathConnectedSpace (E 3) (Sphere 3)
  rw [eq]
  exact CircleAtlas.extend_ratio hu

end TwoLink.External
