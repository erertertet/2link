module

public import TwoLink.External.MorseCritical
public import TwoLink.External.SardFiber

/-!
# Smooth regular levels of a real function on a manifold

The dimension parameter is the dimension of the level. Charts retain
the original subspace topology and are obtained from scalar product
charts by omitting the height coordinate.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Manifold Topology Function

structure Level (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    (f : X → ℝ) (c : ℝ) : Prop where
  smooth : Smooth (n+1) f
  regular : ∀ x, f x = c → ¬ Critical (n+1) f x

namespace Level

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {c : ℝ} (L : Level n f c)

def Space (_ : Level n f c) := {x : X // f x = c}

instance : TopologicalSpace L.Space := inferInstanceAs (TopologicalSpace {x : X // f x = c})

def incl (p : L.Space) : X := (show {x : X // f x = c} from p).val

def point (x : X) (h : f x = c) : L.Space := (⟨x,h⟩ : {x : X // f x = c})

@[simp] lemma incl_point (x : X) (h : f x = c) : L.incl (L.point x h) = x := rfl

lemma height (p : L.Space) : f (L.incl p) = c :=
  (show {x : X // f x = c} from p).property

lemma incl_embedding : IsEmbedding L.incl := IsEmbedding.subtypeVal

lemma injective : Injective L.incl := L.incl_embedding.injective

lemma continuous : Continuous L.incl := L.incl_embedding.continuous

instance [T2Space X] : T2Space L.Space := L.incl_embedding.t2Space

instance [SecondCountableTopology X] : SecondCountableTopology L.Space :=
  L.incl_embedding.secondCountableTopology

lemma range_incl : range L.incl = f ⁻¹' {c} := by
  ext x
  exact ⟨by rintro ⟨p,rfl⟩; exact L.height p,fun h => ⟨L.point x h,rfl⟩⟩

lemma compact (hc : IsCompact (f ⁻¹' {c})) : CompactSpace L.Space := by
  rw [← isCompact_univ_iff,L.incl_embedding.isCompact_iff,image_univ,L.range_incl]
  exact hc

structure Chart (p : L.Space) where
  e : OpenPartialHomeomorph X (ℝ × E n)
  center : L.incl p ∈ e.source
  first : ∀ x ∈ e.source, (e x).1 = f x
  direct : ContMDiffOn (𝓡 (n+1)) 𝓘(ℝ,ℝ × E n) ∞ e e.source
  inverse : ContMDiffOn 𝓘(ℝ,ℝ × E n) (𝓡 (n+1)) ∞ e.symm e.target

namespace Chart

variable {L} {p : L.Space} (A : L.Chart p)

lemma slice {x : L.Space} (hx : L.incl x ∈ A.e.source) :
    A.e (L.incl x) = (c,(A.e (L.incl x)).2) :=
  Prod.ext ((A.first _ hx).trans (L.height _)) rfl

lemma lift_height {v : E n} (hv : (c,v) ∈ A.e.target) : f (A.e.symm (c,v)) = c :=
  (A.first _ (A.e.map_target hv)).symm.trans (congrArg Prod.fst (A.e.right_inv hv))

open Classical in
def lift (v : E n) : L.Space :=
  if h : (c,v) ∈ A.e.target then L.point _ (A.lift_height h) else p

lemma lift_val {v : E n} (hv : (c,v) ∈ A.e.target) :
    L.incl (A.lift v) = A.e.symm (c,v) := by simp [lift,hv]

def coord : OpenPartialHomeomorph L.Space (E n) where
  toFun x := (A.e (L.incl x)).2
  invFun := A.lift
  source := L.incl ⁻¹' A.e.source
  target := Prod.mk c ⁻¹' A.e.target
  map_source' x hx := (A.slice hx) ▸ A.e.map_source hx
  map_target' v hv := by
    rw [mem_preimage,A.lift_val hv]
    exact A.e.map_target hv
  left_inv' x hx := by
    have hv : (c,(A.e (L.incl x)).2) ∈ A.e.target :=
      (A.slice hx) ▸ A.e.map_source hx
    exact L.injective ((A.lift_val hv).trans (by rw [← A.slice hx,A.e.left_inv hx]))
  right_inv' v hv := by rw [A.lift_val hv,A.e.right_inv hv]
  open_source := A.e.open_source.preimage L.continuous
  open_target := A.e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (A.e.continuousOn.comp L.continuous.continuousOn
    (mapsTo_preimage _ _)).snd
  continuousOn_invFun := (L.incl_embedding.isInducing.continuousOn_iff (f := A.lift)).mpr
    ((A.e.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (mapsTo_preimage _ _)).congr (fun _ hv => A.lift_val hv))

lemma transition {q : L.Space} (B : L.Chart q) :
    ContDiffOn ℝ ∞ (A.coord.symm.trans B.coord) (A.coord.symm.trans B.coord).source := by
  intro v hv
  have h : A.e.symm (c,v) ∈ B.e.source := by
    rw [← A.lift_val hv.1]
    exact hv.2
  have hd := B.direct.contMDiffAt (B.e.open_source.mem_nhds h)
  have hc := A.inverse.contMDiffAt (A.e.open_target.mem_nhds hv.1)
  have h₀ : ContDiffAt ℝ ∞ (fun v : E n => (c,v)) v := contDiffAt_const.prodMk contDiffAt_id
  have hs := (contMDiffAt_iff_contDiffAt.mp (hd.comp v (hc.comp v h₀.contMDiffAt))).snd
  apply ContDiffAt.contDiffWithinAt
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [A.coord.open_target.mem_nhds hv.1] with y hy
  change (B.e (L.incl (A.lift y))).2 = (B.e (A.e.symm (c,y))).2
  rw [A.lift_val hy]

end Chart

variable [IsManifold (𝓡 (n+1)) ∞ X]

theorem chart_exists (p : L.Space) : Nonempty (L.Chart p) := by
  let x := L.incl p
  let a := chart (n+1) x
  have hx : x ∈ a.source := mem_chart_source _ _
  have hn : fderiv ℝ (f ∘ a.symm) (a x) ≠ 0 :=
    mt (critical_iff L.smooth hx).mpr (L.regular x (L.height p))
  have hs : ContDiffOn ℝ ∞ (f ∘ a.symm) a.target :=
    fun _ hz => (local_smooth L.smooth hz).contDiffWithinAt
  obtain ⟨A,hA⟩ := Sard.linear_split hn
  have ha : Surjective (fderiv ℝ (f ∘ a.symm) (a x)) := by
    intro t
    exact ⟨A.symm (t,0),by rw [← hA,A.apply_symm_apply]⟩
  have dim : Module.finrank ℝ (E (n+1)) = Module.finrank ℝ ℝ + Module.finrank ℝ (E n) := by
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,Module.finrank_self,Nat.add_comm]
  obtain ⟨e,he,hx',_,hc,hd⟩ := Sard.product_chart a.open_target hs (a.map_source hx) ha dim
  refine ⟨⟨a.trans e,⟨hx,hx'⟩,?_,?_,?_⟩⟩
  · intro y hy
    change (e (a y)).1 = f y
    rw [he,comp_apply,a.left_inv hy.1]
  · intro y hy
    have h : ContDiffAt ℝ ∞ e (a y) := hc.contDiffAt (e.open_source.mem_nhds hy.2)
    exact (h.contMDiffAt.comp y
      (contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hy.1))).contMDiffWithinAt
  · intro z hz
    exact ((contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds hz.2)).comp z
      (hd.contDiffAt (e.open_target.mem_nhds hz.1)).contMDiffAt).contMDiffWithinAt

def coordinates (p : L.Space) := Classical.choice (L.chart_exists p)

instance : ChartedSpace (E n) L.Space where
  atlas := range fun p : L.Space => (L.coordinates p).coord
  chartAt p := (L.coordinates p).coord
  mem_chart_source p := (L.coordinates p).center
  chart_mem_atlas p := ⟨p,rfl⟩

instance : IsManifold (𝓡 n) ∞ L.Space := by
  apply isManifold_of_contDiffOn
  rintro a b ⟨p,rfl⟩ ⟨q,rfl⟩
  exact ((L.coordinates p).transition (L.coordinates q)).mono (fun _ hy => hy.1)

end Level

end TwoLink.External.Morse
