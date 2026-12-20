module

public import TwoLink.External.DiagLocal
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Diagonal charts

Choose arbitrarily small charts onto the entire vector space. The
complement of the diagonal in a chart square is a product of the chart
with punctured affine space. In these coordinates radial projection
is a homotopy equivalence.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set Filter
open scoped Topology

abbrev Model := EuclideanSpace ℝ (Fin 5)

abbrev off (X : Type) := (diagonal X)ᶜ

structure Chart (X : Type) [TopologicalSpace X] where
  U : Set X
  isOpen : IsOpen U
  e : U ≃ₜ Model

namespace Chart

variable {X : Type} [TopologicalSpace X] {x : X} {W : Set X}

theorem small [ChartedSpace Model X] (h : W ∈ 𝓝 x) :
    ∃ c : Chart X, x ∈ c.U ∧ c.U ⊆ W := by
  let e := chartAt Model x
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht : e.symm ⁻¹' W ∈ 𝓝 (e x) := by
    change W ∈ map e.symm (𝓝 (e x))
    rw [e.symm_map_nhds_eq hx]
    exact h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hx)) ht)
  let b := Metric.ball (e x) r
  let g := e.symm.restr b
  have hg : g.source = b := by
    rw [OpenPartialHomeomorph.restr_source' _ _ Metric.isOpen_ball]
    exact inter_eq_self_of_subset_right (hs.trans inter_subset_left)
  have eq : b ≃ₜ Model := by
    let j := (OpenPartialHomeomorph.univBall (E := Model) (e x) r).toHomeomorphSourceTarget
    rw [OpenPartialHomeomorph.univBall_target _ hr,
      OpenPartialHomeomorph.univBall_source] at j
    exact j.symm.trans (Homeomorph.Set.univ _)
  refine ⟨⟨g.target,g.open_target,g.toHomeomorphSourceTarget.symm.trans
    ((Homeomorph.setCongr hg).trans eq)⟩,?_,?_⟩
  · change x ∈ g.target
    rw [← g.image_source_eq_target,hg]
    exact ⟨e x,Metric.mem_ball_self hr,e.left_inv hx⟩
  · change g.target ⊆ W
    rw [← g.image_source_eq_target,hg]
    rintro _ ⟨y,hy,rfl⟩
    exact (hs hy).2

variable (c : Chart X)

abbrev sq := c.U ×ˢ c.U

abbrev punctured := c.sq ∩ off X

instance contractible : ContractibleSpace c.U := c.e.contractibleSpace

instance sq_contractible : ContractibleSpace c.sq :=
  (Homeomorph.Set.prod c.U c.U).contractibleSpace

lemma square_open : IsOpen c.sq := c.isOpen.prod c.isOpen

lemma connected : IsPreconnected c.U :=
  isPreconnected_iff_preconnectedSpace.mpr inferInstance

theorem small_square [ChartedSpace Model X] {V : Set (X × X)} (h : V ∈ 𝓝 (x,x)) :
    ∃ c : Chart X, x ∈ c.U ∧ c.sq ⊆ V := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨c,hx,hc⟩ := small (inter_mem hs ht)
  exact ⟨c,hx,(Set.prod_mono (hc.trans inter_subset_left)
    (hc.trans inter_subset_right)).trans hst⟩

abbrev Punct := ({0}ᶜ : Set Model)

def base (z : c.punctured) : c.U := ⟨z.val.1,z.property.1.1⟩

def tip (z : c.punctured) : c.U := ⟨z.val.2,z.property.1.2⟩

lemma base_continuous : Continuous c.base := continuous_subtypeVal.fst.subtype_mk _

lemma tip_continuous : Continuous c.tip := continuous_subtypeVal.snd.subtype_mk _

def delta (z : c.punctured) : c.U × Punct :=
  (c.base z,⟨c.e (c.tip z) - c.e (c.base z),by
    intro hz
    have he : c.tip z = c.base z := c.e.injective (sub_eq_zero.mp hz)
    exact z.property.2 (congrArg Subtype.val he.symm)⟩)


def undelta (v : c.U × Punct) : c.punctured :=
  ⟨(v.1.val,(c.e.symm (v.2.val + c.e v.1)).val),⟨v.1.property,Subtype.property _⟩,by
    intro hz
    have he : v.1 = c.e.symm (v.2.val + c.e v.1) := Subtype.ext hz
    exact v.2.property (add_right_cancel
      ((c.e.eq_symm_apply.mp he).symm.trans (zero_add _).symm))⟩

def difference : c.punctured ≃ₜ c.U × Punct where
  toFun := c.delta
  invFun := c.undelta
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (c.e.symm (c.e (c.tip z) - c.e (c.base z) + c.e (c.base z))).val = (c.tip z).val
    rw [sub_add_cancel,c.e.symm_apply_apply]
  right_inv v := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change c.e (c.e.symm (v.2.val + c.e v.1)) - c.e v.1 = v.2.val
    rw [c.e.apply_symm_apply,add_sub_cancel_right]
  continuous_toFun := c.base_continuous.prodMk
    (((c.e.continuous.comp c.tip_continuous).sub
      (c.e.continuous.comp c.base_continuous)).subtype_mk _)
  continuous_invFun := (continuous_fst.subtypeVal.prodMk (c.e.symm.continuous.comp
    (continuous_snd.subtypeVal.add (c.e.continuous.comp continuous_fst))).subtypeVal).subtype_mk _

def radial : ContinuousMap.HomotopyEquiv Punct (Sphere 4) := by
  let R := Set.Ioi (0:ℝ)
  have : ContractibleSpace R :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  let h := (ContractibleSpace.hequiv_unit R).some
  exact ((homeomorphUnitSphereProd Model).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl (Sphere 4)).prodCongr h)).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv

def projection : ContinuousMap.HomotopyEquiv c.punctured (Sphere 4) :=
  let h := (ContractibleSpace.hequiv_unit c.U).some
  (c.difference.toHomotopyEquiv.trans (h.prodCongr radial)).trans
    (Homeomorph.uniqueProd Unit _).toHomotopyEquiv

theorem projection_val (z : c.punctured) :
    (c.projection.toFun z).val = ‖c.e (c.tip z) - c.e (c.base z)‖⁻¹ •
      (c.e (c.tip z) - c.e (c.base z)) :=
  by
    change ((homeomorphUnitSphereProd Model) (c.delta z).2).1.val = _
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    rfl

end Chart
end TwoLink.External.Diag
