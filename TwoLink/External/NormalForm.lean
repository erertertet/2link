module

public import TwoLink.Reduction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Interior immersion normal form

For a map smooth on a neighbourhood of an interior point with interior
image, construct a chart using the local inverse of a transverse extension.
Keeping smoothness on a neighbourhood matters at infinite order, where
pointwise regularity permits different neighbourhoods for each order.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External
namespace NormalForm

open Manifold Set Filter
open scoped Manifold Topology ContDiff unitInterval

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {H G K : Type} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace K]
  {L : ModelWithCorners ℝ A H} {J : ModelWithCorners ℝ B G} {U : ModelWithCorners ℝ C K}
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H X] [ChartedSpace G Y] [ChartedSpace K Z]

/-- Smooth local changes of coordinates without having to fix a radius. -/
structure Change (L : ModelWithCorners ℝ A H) (J : ModelWithCorners ℝ B G)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace G Y] (u : X → Y) (v : Y → X) (x : X) (y : Y) : Prop where
  at_point : u x = y
  forward : ∀ᶠ p in 𝓝 x, ContMDiffAt L J ∞ u p
  backward : ∀ᶠ q in 𝓝 y, ContMDiffAt J L ∞ v q
  left : ∀ᶠ p in 𝓝 x, v (u p) = p
  right : ∀ᶠ q in 𝓝 y, u (v q) = q

namespace Change

variable {u : X → Y} {v : Y → X} {x : X} {y : Y} {z : Z}

lemma other (d : Change L J u v x y) : v y = x := d.at_point ▸ d.left.self_of_nhds

lemma symm (d : Change L J u v x y) : Change J L v u y x :=
  ⟨d.other,d.backward,d.forward,d.right,d.left⟩

lemma tends (d : Change L J u v x y) : Tendsto u (𝓝 x) (𝓝 y) := by
  rw [← d.at_point]
  exact d.forward.self_of_nhds.continuousAt

lemma trans {g : Y → Z} {k : Z → Y} (d : Change L J u v x y) (e : Change J U g k y z) :
    Change L U (g ∘ u) (v ∘ k) x z where
  at_point := by rw [Function.comp_apply,d.at_point,e.at_point]
  forward := (d.forward.and (d.tends.eventually e.forward)).mono fun p h => h.2.comp p h.1
  backward := (e.backward.and (e.symm.tends.eventually d.backward)).mono fun p h => h.2.comp p h.1
  left := (d.left.and (d.tends.eventually e.left)).mono fun p h => by
    simp only [Function.comp_apply,h.2,h.1]
  right := (e.right.and (e.symm.tends.eventually d.right)).mono fun p h => by
    simp only [Function.comp_apply,h.2,h.1]

lemma linear (e : A ≃L[ℝ] B) (a : A) : Change 𝓘(ℝ,A) 𝓘(ℝ,B) e e.symm a (e a) :=
  ⟨rfl,Eventually.of_forall fun _ => contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt,
    Eventually.of_forall fun _ => contMDiffAt_iff_contDiffAt.mpr e.symm.contDiff.contDiffAt,
    Eventually.of_forall e.symm_apply_apply,Eventually.of_forall e.apply_symm_apply⟩

lemma model {a : A} (h : a ∈ interior (range L)) :
    Change 𝓘(ℝ,A) L L.symm L a (L.symm a) where
  at_point := rfl
  forward := (isOpen_interior.eventually_mem h).mono fun _ hz =>
    (L.contMDiffOn_symm _ (interior_subset hz)).contMDiffAt (mem_interior_iff_mem_nhds.mp hz)
  backward := Eventually.of_forall fun _ => L.contMDiff _
  left := (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp h)).mono fun _ hz =>
    L.right_inv hz
  right := Eventually.of_forall fun _ => L.left_inv _

lemma chart [IsManifold L ∞ X] (h : L.IsInteriorPoint x) :
    Change L 𝓘(ℝ,A) (extChartAt L x) (extChartAt L x).symm x (extChartAt L x x) := by
  have ht := extChartAt_target_mem_nhdsWithin («I» := L) x
  rw [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint h)] at ht
  refine ⟨rfl,?_,?_,?_,?_⟩
  · filter_upwards [extChartAt_source_mem_nhds («I» := L) x] with q hq
    exact contMDiffAt_extChartAt' (by simpa using hq)
  · filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr ht)] with q hq
    exact (contMDiffOn_extChartAt_symm x q hq.self_of_nhds).contMDiffAt hq
  · filter_upwards [extChartAt_source_mem_nhds («I» := L) x] with q hq
    exact (extChartAt L x).left_inv hq
  · filter_upwards [ht] with q hq
    exact (extChartAt L x).right_inv hq

/-- Shrink both sides of a smooth change of coordinates to obtain a chart
in the maximal atlas. -/
lemma atlas [IsManifold L ∞ X] {u : X → H} {v : H → X} {a : H}
    (d : Change L L u v x a) :
    ∃ φ : OpenPartialHomeomorph X H, x ∈ φ.source ∧
      φ ∈ IsManifold.maximalAtlas L ∞ X ∧ (φ : X → H) = u := by
  obtain ⟨s,hs,os,xs⟩ := mem_nhds_iff.mp (d.forward.and d.left)
  obtain ⟨t,ht,ot,at'⟩ := mem_nhds_iff.mp (d.backward.and d.right)
  have ou : IsOpen (s ∩ u ⁻¹' t) := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (os.mem_nhds hp.1) ((hs hp.1).1.continuousAt.preimage_mem_nhds (ot.mem_nhds hp.2))
  have ov : IsOpen (t ∩ v ⁻¹' s) := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (ot.mem_nhds hp.1) ((ht hp.1).1.continuousAt.preimage_mem_nhds (os.mem_nhds hp.2))
  let φ : OpenPartialHomeomorph X H :=
    { toFun := u
      invFun := v
      source := s ∩ u ⁻¹' t
      target := t ∩ v ⁻¹' s
      map_source' := fun p hp => ⟨hp.2,show v (u p) ∈ s by rw [(hs hp.1).2]; exact hp.1⟩
      map_target' := fun p hp => ⟨hp.2,show u (v p) ∈ t by rw [(ht hp.1).2]; exact hp.1⟩
      left_inv' := fun _ hp => (hs hp.1).2
      right_inv' := fun _ hp => (ht hp.1).2
      open_source := ou
      open_target := ov
      continuousOn_toFun := fun _ hp => (hs hp.1).1.continuousAt.continuousWithinAt
      continuousOn_invFun := fun _ hp => (ht hp.1).1.continuousAt.continuousWithinAt }
  refine ⟨φ,⟨xs,show u x ∈ t by rwa [d.at_point]⟩,?_,rfl⟩
  exact φ.mem_maximalAtlas_of_contMDiffOn (fun _ hp => (hs hp.1).1.contMDiffWithinAt)
    (fun _ hp => (ht hp.1).1.contMDiffWithinAt)

end Change

/-- A smooth inverse on one common neighbourhood follows from the
openness of invertibility of the derivative. -/
lemma invert [CompleteSpace A] {g : A → B} {a : A} {e : A ≃L[ℝ] B}
    (hs : ∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ g q) (hd : HasFDerivAt g (e : A →L[ℝ] B) a) :
    ∃ u : B → A, Change 𝓘(ℝ,A) 𝓘(ℝ,B) g u a (g a) := by
  have h := hs.self_of_nhds
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let φ := h.toOpenPartialHomeomorph g hd hn
  have ha : a ∈ φ.source := h.mem_toOpenPartialHomeomorph_source hd hn
  have hb : g a ∈ φ.target := φ.map_source ha
  have hI : (fderiv ℝ g a).IsInvertible := ⟨e,hd.fderiv.symm⟩
  have hi := (h.continuousAt_fderiv hn).eventually hI.eventually_nhds
  have tend : Tendsto φ.symm (𝓝 (g a)) (𝓝 a) := by
    have he : φ.symm (g a) = a := φ.left_inv ha
    have hh := (φ.symm.continuousAt hb).tendsto
    rwa [he] at hh
  refine ⟨φ.symm,rfl,hs.mono (fun _ hq => contMDiffAt_iff_contDiffAt.mpr hq),?_,?_,?_⟩
  · filter_upwards [tend.eventually hs,tend.eventually hi,φ.open_target.mem_nhds hb]
      with y hy hy' hy''
    obtain ⟨u,heu⟩ := hy'
    apply contMDiffAt_iff_contDiffAt.mpr
    exact φ.contDiffAt_symm (f₀' := u) hy''
      (by rw [heu]; exact (hy.differentiableAt hn).hasFDerivAt) hy
  · filter_upwards [φ.open_source.mem_nhds ha] with p hp
    exact φ.left_inv hp
  · filter_upwards [φ.open_target.mem_nhds hb] with p hp
    exact φ.right_inv hp

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

/-- Add a complementary variable so the derivative becomes an isomorphism. -/
lemma transverse {g : A → B} {a : A} {d : A →L[ℝ] B}
    (hs : ∀ᶠ q in 𝓝 a, ContDiffAt ℝ ∞ g q) (hd : HasFDerivAt g d a)
    (hi : d.HasLeftInverse) :
    ∃ (φ : B → A × hi.complement) (ψ : A × hi.complement → B),
      Change 𝓘(ℝ,B) 𝓘(ℝ,A × hi.complement) φ ψ (g a) (a,0) ∧
      ∀ᶠ q in 𝓝 a, φ (g q) = (q,0) := by
  let D := hi.complement
  let e : (A × D) ≃L[ℝ] B :=
    (((LinearEquiv.ofInjective d.toLinearMap hi.injective).prodCongr (LinearEquiv.refl ℝ D)).trans
      (d.range.prodEquivOfIsCompl D hi.isCompl_complement)).toContinuousLinearEquiv
  let G : A × D → B := fun q => g q.1 + q.2.val
  have he (x : A) : G (x,0) = g x := add_zero _
  have hG : ∀ᶠ q in 𝓝 (a,(0 : D)), ContDiffAt ℝ ∞ G q := by
    filter_upwards [continuousAt_fst.eventually hs] with q hq
    exact (hq.comp q contDiffAt_fst).add (D.subtypeL.contDiff.contDiffAt.comp q contDiffAt_snd)
  have hD : HasFDerivAt G (e : (A × D) →L[ℝ] B) (a,0) := by
    exact (hd.comp (a,(0 : D)) (hasFDerivAt_fst ..)).add
      (D.subtypeL.hasFDerivAt.comp _ (hasFDerivAt_snd ..))
  obtain ⟨φ,hφ⟩ := invert hG hD
  refine ⟨φ,G,?_,?_⟩
  · rw [← he a]
    exact hφ.symm
  · have cont : ContinuousAt (fun q : A => (q,(0 : D))) a := by fun_prop
    filter_upwards [cont.eventually hφ.left] with q hq
    rw [← he q]
    exact hq

variable [IsManifold L ∞ X] [IsManifold J ∞ Y]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
lemma finish {f : X → Y} {p : X} (hf : ContinuousAt f p)
    (e : (A × C) ≃L[ℝ] B) {u : Y → G} {v : G → Y} {q : G}
    (hu : Change J J u v (f p) q)
    (h : ∀ᶠ x in 𝓝 p, J (u (f x)) = e (extChartAt L p x,0)) :
    IsImmersionAt L J ∞ f p := by
  obtain ⟨φ,hφ,mφ,rfl⟩ := hu.atlas
  obtain ⟨s,hs,os,ps⟩ := mem_nhds_iff.mp h
  let ψ := (chartAt H p).restr s
  have hψ : p ∈ ψ.source := by
    rw [show ψ.source = _ from (chartAt H p).restr_source' s os]
    exact ⟨mem_chart_source H p,ps⟩
  refine IsImmersionAt.mk_of_continuousAt hf e ψ φ hψ hφ
    (restr_mem_maximalAtlas (contDiffGroupoid ∞ L) (IsManifold.chart_mem_maximalAtlas p) os)
    mφ ?_
  intro a ha
  let x := (ψ.extend L).symm a
  have hx : x ∈ (ψ.extend L).source := (ψ.extend L).map_target ha
  rw [OpenPartialHomeomorph.extend_source,
    show ψ.source = _ from (chartAt H p).restr_source' s os] at hx
  have eq : extChartAt L p x = a := (ψ.extend L).right_inv ha
  change J (φ (f x)) = e (a,0)
  exact (hs hx.2).trans (congrArg (fun z => e (z,0)) eq)

/-- At interior points one can use ordinary inverse function theory. The
last hypothesis on the linear coordinates ensures that inclusion into
the target model sends the chosen point into its interior. -/
theorem immersion {f : X → Y} {p : X}
    (hp : L.IsInteriorPoint p) (hq : J.IsInteriorPoint (f p))
    (hf : ∀ᶠ x in 𝓝 p, ContMDiffAt L J ∞ f x)
    (hi : IsDiffImmersionAt L J f p)
    (adapt : ∀ D : Submodule ℝ B, Module.finrank ℝ A + Module.finrank ℝ D =
      Module.finrank ℝ B → ∃ e : (A × D) ≃L[ℝ] B,
        e (extChartAt L p p,0) ∈ interior (range J)) :
    IsImmersionAt L J ∞ f p := by
  let g := writtenInExtChartAt L J p f
  let a := extChartAt L p p
  have ha := Change.chart hp
  have hb := Change.chart hq
  have hg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z := by
    have ht := hi.continuousAt.tendsto.comp ha.symm.tends
    filter_upwards [ha.backward,ha.symm.tends.eventually hf,ht.eventually hb.forward]
      with z hz hz' hz''
    exact contMDiffAt_iff_contDiffAt.mp (hz''.comp z (hz'.comp z hz))
  have eq : g a = extChartAt J (f p) (f p) := by
    change extChartAt J (f p) (f ((extChartAt L p).symm (extChartAt L p p))) = _
    rw [ha.other]
  let d := fderiv ℝ g a
  have hd : d.HasLeftInverse := by
    have hin := hi.mfderiv_injective
    rw [mfderiv,ite_eq_left hi.mdifferentiableAt,
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hp)] at hin
    apply ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    intro x y h
    apply (tangentSpaceCastModel L p).symm.injective
    apply hin
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (tangentSpaceCastModel J (f p)).symm h
  have hr := Submodule.finrank_add_eq_of_isCompl hd.isCompl_complement
  rw [LinearMap.finrank_range_of_inj hd.injective] at hr
  obtain ⟨e,he⟩ := adapt _ hr
  have der : HasFDerivAt g d a := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨φ,ψ,hφ,hgφ⟩ := transverse hg der hd
  rw [eq] at hφ
  have ch := ((hb.trans hφ).trans (Change.linear e (a,0))).trans (Change.model he)
  refine finish hi.continuousAt e ch ?_
  have ht : ∀ᶠ z in 𝓝 a, e (z,0) ∈ range J :=
    (show ContinuousAt (fun z => e (z,0)) a by fun_prop).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp he))
  filter_upwards [ha.left,ha.tends.eventually hgφ,ha.tends.eventually ht]
    with x hx hx' hx''
  have eqx : g (extChartAt L p x) = extChartAt J (f p) (f x) := by
    change extChartAt J (f p) (f ((extChartAt L p).symm (extChartAt L p x))) = _
    rw [hx]
  change J (J.symm (e (φ (extChartAt J (f p) (f x))))) = _
  rw [← eqx,hx',J.right_inv hx'']

/-- The first factor is boundaryless, so only the interval coordinate
can contribute a boundary point. -/
lemma sphere_time {n : ℕ} {p : Sphere n × I} (hp : p.2 ∈ Set.Ioo (0 : I) 1) :
    ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint p := by
  rw [ModelWithCorners.IsInteriorPoint,ModelWithCorners.range_prod,interior_prod_eq]
  refine ⟨?_,Icc_isInteriorPoint_interior (p := p.2) hp⟩
  simp

/-- The linear inclusion of the source and its complement can preserve
the time coordinate exactly by grouping the complement with the spatial
coordinates. -/
lemma preserve_time (p : Sphere 2 × I) (hp : p.2 ∈ Set.Ioo (0 : I) 1)
    (D : Submodule ℝ (E 4 × E 1))
    (h : Module.finrank ℝ (E 2 × E 1) + Module.finrank ℝ D = Module.finrank ℝ (E 4 × E 1)) :
    ∃ e : ((E 2 × E 1) × D) ≃L[ℝ] E 4 × E 1,
      e (extChartAt ((𝓡 2).prod (𝓡∂ 1)) p p,0) ∈ interior (range ((𝓡 4).prod (𝓡∂ 1))) := by
  have he : Module.finrank ℝ (E 2 × D) = Module.finrank ℝ (E 4) := by
    rw [Module.finrank_prod,Module.finrank_prod] at h
    rw [Module.finrank_prod]
    omega
  let spatial : (E 2 × D) ≃L[ℝ] E 4 := ContinuousLinearEquiv.ofFinrankEq he
  let e : ((E 2 × E 1) × D) ≃L[ℝ] E 4 × E 1 :=
    (ContinuousLinearEquiv.prodAssoc ℝ (E 2) (E 1) D).trans
      (((ContinuousLinearEquiv.refl ℝ (E 2)).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ (E 1) D)).trans
        ((ContinuousLinearEquiv.prodAssoc ℝ (E 2) D (E 1)).symm.trans
          (spatial.prodCongr (ContinuousLinearEquiv.refl ℝ (E 1)))))
  refine ⟨e,?_⟩
  rw [ModelWithCorners.range_prod,interior_prod_eq]
  refine ⟨?_,Icc_isInteriorPoint_interior (p := p.2) hp⟩
  simp

end NormalForm

open Manifold Filter
open scoped Manifold Topology ContDiff unitInterval

/-- On the interior of a cylinder, smoothness in a neighbourhood and
a split differential give the local normal form of an immersion. -/
theorem interior_normal_form (f : Sphere 2 × I → Sphere 4 × I) (p : Sphere 2 × I)
    (hp : p.2 ∈ Set.Ioo (0 : I) 1) (hq : (f p).2 ∈ Set.Ioo (0 : I) 1)
    (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ f q)
    (hi : IsDiffImmersionAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) f p) :
    IsImmersionAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 4).prod (𝓡∂ 1)) ∞ f p :=
  NormalForm.immersion (NormalForm.sphere_time hp) (NormalForm.sphere_time hq)
    hf hi (NormalForm.preserve_time p hp)

end TwoLink.External
