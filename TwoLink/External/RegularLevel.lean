module

public import TwoLink.External.SardFiber
public import TwoLink.External.NormalForm
public import TwoLink.External.Glue

/-!
# The manifold of a regular zero level

Use a chart which takes the map as its first coordinate, then
restrict the inverse to the zero slice. The resulting atlas keeps the
subspace topology and the inclusion into the original vector space.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open scoped ContDiff Manifold Topology
open Function Set Filter Topology Manifold

structure RegularLevel (A B D : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] where
  dim : Module.finrank ℝ A = Module.finrank ℝ B + Module.finrank ℝ D
  U : Set A
  g : A → B
  opened : IsOpen U
  smooth : ContDiffOn ℝ ∞ g U
  regular : ∀ x ∈ U, g x = 0 → Surjective (fderiv ℝ g x)

namespace RegularLevel

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : RegularLevel A B D)

abbrev Space := {x : A // x ∈ P.U ∧ P.g x = 0}

def incl (x : P.Space) : A := x.val

theorem incl_embedding : IsEmbedding P.incl := IsEmbedding.subtypeVal

structure Chart (p : P.Space) where
  e : OpenPartialHomeomorph A (B × D)
  first : ∀ z, (e z).1 = P.g z
  center : p.val ∈ e.source
  inside : e.source ⊆ P.U
  direct : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target

namespace Chart

variable {P} {p : P.Space} (c : P.Chart p)

lemma slice (x : P.Space) : c.e x.val = (0,(c.e x.val).2) :=
  Prod.ext ((c.first x.val).trans x.property.2) rfl

lemma lift_mem {v : D} (hv : (0,v) ∈ c.e.target) :
    c.e.symm (0,v) ∈ P.U ∧ P.g (c.e.symm (0,v)) = 0 :=
  ⟨c.inside (c.e.map_target hv),(c.first _).symm.trans (congrArg Prod.fst (c.e.right_inv hv))⟩

open Classical in
def lift (v : D) : P.Space :=
  if h : (0,v) ∈ c.e.target then ⟨c.e.symm (0,v),c.lift_mem h⟩ else p

lemma lift_val {v : D} (hv : (0,v) ∈ c.e.target) :
    (c.lift v).val = c.e.symm (0,v) := by simp [lift,hv]

def chart : OpenPartialHomeomorph P.Space D where
  toFun x := (c.e x.val).2
  invFun := c.lift
  source := Subtype.val ⁻¹' c.e.source
  target := Prod.mk 0 ⁻¹' c.e.target
  map_source' x hx := (c.slice x) ▸ c.e.map_source hx
  map_target' v hv := by
    rw [mem_preimage,c.lift_val hv]
    exact c.e.map_target hv
  left_inv' x hx := by
    have hv : (0,(c.e x.val).2) ∈ c.e.target := (c.slice x) ▸ c.e.map_source hx
    exact Subtype.ext ((c.lift_val hv).trans (by rw [← c.slice x,c.e.left_inv hx]))
  right_inv' v hv := by rw [c.lift_val hv,c.e.right_inv hv]
  open_source := c.e.open_source.preimage continuous_subtypeVal
  open_target := c.e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (c.e.continuousOn.comp continuous_subtypeVal.continuousOn
    (mapsTo_preimage _ _)).snd
  continuousOn_invFun := (P.incl_embedding.isInducing.continuousOn_iff (f := c.lift)).mpr <|
    (c.e.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (mapsTo_preimage _ _)).congr (fun _ hv => c.lift_val hv)

lemma transition {q : P.Space} (d : P.Chart q) :
    ContDiffOn ℝ ∞ (c.chart.symm.trans d.chart) (c.chart.symm.trans d.chart).source := by
  intro v hv
  have h : c.e.symm (0,v) ∈ d.e.source := by
    rw [← c.lift_val hv.1]
    exact hv.2
  have hd := d.direct.contDiffAt (d.e.open_source.mem_nhds h)
  have hc := c.inverse.contDiffAt (c.e.open_target.mem_nhds hv.1)
  have hs := (hd.comp v (hc.comp v (contDiffAt_const.prodMk contDiffAt_id))).snd
  apply ContDiffAt.contDiffWithinAt
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [c.chart.open_target.mem_nhds hv.1] with z hz
  change (d.e (c.lift z).val).2 = (d.e (c.e.symm (0,z))).2
  rw [c.lift_val hz]

end Chart

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]

def coordinates (p : P.Space) : P.Chart p := by
  have ex := Sard.product_chart P.opened P.smooth p.property.1
    (P.regular _ p.property.1 p.property.2) P.dim
  have h := ex.choose_spec
  exact ⟨ex.choose,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

instance : ChartedSpace D P.Space where
  atlas := range fun p : P.Space => (P.coordinates p).chart
  chartAt p := (P.coordinates p).chart
  mem_chart_source p := (P.coordinates p).center
  chart_mem_atlas p := ⟨p,rfl⟩

instance : IsManifold 𝓘(ℝ,D) ∞ P.Space := by
  apply isManifold_of_contDiffOn
  rintro c d ⟨p,rfl⟩ ⟨q,rfl⟩
  exact ((P.coordinates p).transition (P.coordinates q)).mono (fun _ hy => hy.1)

theorem incl_smooth : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ P.incl := by
  intro x
  let c := P.coordinates x
  have hx : x ∈ c.chart.source := c.center
  have hs : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.chart x :=
    contMDiffOn_chart.contMDiffAt ((chartAt D x).open_source.mem_nhds hx)
  have he : (0,c.chart x) ∈ c.e.target := c.chart.map_source hx
  have hd := (c.inverse.contDiffAt (c.e.open_target.mem_nhds he)).contMDiffAt
  have h0 : ContDiffAt ℝ ∞ (fun v : D => ((0 : B),v)) (c.chart x) :=
    contDiffAt_const.prodMk contDiffAt_id
  refine (hd.comp x (h0.contMDiffAt.comp x hs)).congr_of_eventuallyEq ?_
  filter_upwards [c.chart.open_source.mem_nhds hx] with z hz
  change z.val = c.e.symm (0,(c.e z.val).2)
  rw [← c.slice z,c.e.left_inv hz]

theorem incl_injective (x : P.Space) :
    Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,A) P.incl x) := by
  let c := P.coordinates x
  let a : A → D := fun z => (c.e z).2
  have hd : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,D) a (P.incl x) :=
    ((c.direct.contDiffAt (c.e.open_source.mem_nhds c.center)).snd.contMDiffAt).mdifferentiableAt
      (by simp)
  have hh : Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (a ∘ P.incl) x) :=
    (mdifferentiable_chart (I := 𝓘(ℝ,D)) x).mfderiv_injective (mem_chart_source _ _)
  rw [mfderiv_comp x hd ((P.incl_smooth x).mdifferentiableAt (by simp))] at hh
  exact fun _ _ h => hh (congrArg (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,D) a (P.incl x)) h)

theorem embedding : IsSmoothEmbedding 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ P.incl := by
  refine ⟨immersion_of_pointwise fun x => ?_,P.incl_embedding⟩
  refine NormalForm.immersion ?_ ?_ (Eventually.of_forall P.incl_smooth)
    (IsDiffImmersionAt.of_injective_of_finiteDimensional (P.incl_injective x)) ?_
  · simp [ModelWithCorners.IsInteriorPoint]
  · simp [ModelWithCorners.IsInteriorPoint]
  · intro S hs
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,hs]),by simp⟩

theorem lift_smooth {G H M : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {I : ModelWithCorners ℝ G H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → P.Space} {x : M}
    (h : ContMDiffAt I 𝓘(ℝ,A) ∞ (P.incl ∘ f) x) :
    ContMDiffAt I 𝓘(ℝ,D) ∞ f x := by
  apply (ContMDiffAt.iff_comp_isImmersionAt (P.embedding.isImmersion.isImmersionAt _)).mpr
  exact ⟨P.incl_embedding.isInducing.continuousAt_iff.mpr h.continuousAt,h⟩

end RegularLevel

end TwoLink.External
