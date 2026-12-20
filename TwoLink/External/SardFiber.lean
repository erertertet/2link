module

public import TwoLink.External.SardRegular

/-!
# Product charts for a surjective derivative

Near a regular point one can complete the map to a coordinate system.
When the input has infinite order differentiability only at points of
a given subset, the inverse chart retains this property at the images
of those points.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Sard

open scoped ContDiff Topology
open Function Set Filter Metric

variable {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {f : E → F} {x : E} {U : Set E}

theorem linear_product {A : E →L[ℝ] F} (ha : Surjective A)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ D) :
    ∃ e : E ≃L[ℝ] F × D, ∀ z, (e z).1 = A z := by
  have ht : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr ha
  have hk : Module.finrank ℝ A.ker = Module.finrank ℝ D := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [ht,finrank_top,hd] at h
    exact Nat.add_left_cancel h
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hk
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective A.toLinearMap ht
  have hr (v : F) : A (R v) = v := DFunLike.congr_fun hR v
  let a (z : E) : A.ker := ⟨z - R (A z),by change A _ = 0; simp [hr]⟩
  let e : E ≃ₗ[ℝ] F × A.ker :=
    { toFun := fun z => (A z,a z)
      invFun := fun p => p.2.val + R p.1
      left_inv := fun z => sub_add_cancel _ _
      right_inv := by
        rintro ⟨t,z⟩
        have hz : A z.val = 0 := z.property
        apply Prod.ext
        · simp [hz,hr]
        · apply Subtype.ext
          simp [a,hz,hr]
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add A x y
        · apply Subtype.ext
          simp [a]
          abel
      map_smul' := fun t x => by
        apply Prod.ext
        · exact map_smul A t x
        · apply Subtype.ext
          simp [a,smul_sub] }
  exact ⟨e.toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.refl ℝ F).prodCongr L),fun _ => rfl⟩

theorem product_chart_at (hf : ContDiffAt ℝ ∞ f x) (ha : Surjective (fderiv ℝ f x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ D) :
    ∃ e : OpenPartialHomeomorph E (F × D), (∀ z, (e z).1 = f z) ∧ x ∈ e.source ∧
      ∀ z ∈ e.source, ContDiffAt ℝ ∞ f z →
        ContDiffAt ℝ ∞ e z ∧ ContDiffAt ℝ ∞ e.symm (e z) := by
  obtain ⟨A,hA⟩ := linear_product ha hd
  let π := (ContinuousLinearMap.snd ℝ F D).comp A.toContinuousLinearMap
  let φ (y : E) := (f y,π y)
  have hφ : ContDiffAt ℝ ∞ φ x := hf.prodMk π.contDiff.contDiffAt
  have hd' : HasFDerivAt φ A.toContinuousLinearMap x := by
    have he : A.toContinuousLinearMap = (fderiv ℝ f x).prod π :=
      ContinuousLinearMap.ext fun y => Prod.ext (hA y) rfl
    rw [he]
    exact (hf.differentiableAt (by simp)).hasFDerivAt.prodMk π.hasFDerivAt
  have hi : (fderiv ℝ φ x).IsInvertible := ⟨A,hd'.fderiv.symm⟩
  have hn := (hφ.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  obtain ⟨V,hV,hv,hx⟩ := _root_.mem_nhds_iff.mp hn
  let e := (hφ.toOpenPartialHomeomorph φ hd' (by simp)).restrOpen V hv
  refine ⟨e,fun _ => rfl,⟨hφ.mem_toOpenPartialHomeomorph_source hd' (by simp),hx⟩,?_⟩
  intro z hz hf'
  have hφ' : ContDiffAt ℝ ∞ φ z := hf'.prodMk π.contDiff.contDiffAt
  obtain ⟨B,hB⟩ := hV hz.2
  have hb : HasFDerivAt φ B.toContinuousLinearMap z :=
    hB.symm ▸ (hφ'.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hφ',e.contDiffAt_symm (f₀' := B) (e.map_source hz) ?_ ?_⟩
  · rw [e.left_inv hz]
    exact hb
  · rw [e.left_inv hz]
    exact hφ'

theorem product_chart (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) (ha : Surjective (fderiv ℝ f x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ D) :
    ∃ e : OpenPartialHomeomorph E (F × D), (∀ z, (e z).1 = f z) ∧ x ∈ e.source ∧
      e.source ⊆ U ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨e,he,hs,hc⟩ := product_chart_at (hf.contDiffAt (ho.mem_nhds hx)) ha hd
  let c := e.restrOpen U ho
  refine ⟨c,he,⟨hs,hx⟩,fun _ hz => hz.2,fun z hz => ?_,fun z hz => ?_⟩
  · exact (hc z hz.1 (hf.contDiffAt (ho.mem_nhds hz.2))).1.contDiffWithinAt
  · have hm := c.map_target hz
    have h := (hc _ hm.1 (hf.contDiffAt (ho.mem_nhds hm.2))).2
    change ContDiffAt ℝ ∞ c.symm (c (c.symm z)) at h
    rw [c.right_inv hz] at h
    exact h.contDiffWithinAt

theorem finite_charts (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ D)
    {G : Set E} {y : F} (hg : IsCompact G) (hf : ∀ x ∈ G, ContDiffAt ℝ ∞ f x)
    (hr : Regular f G y) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → D → E) (L : ι → Set D),
      (∀ i, IsCompact (L i) ∧ ∀ z ∈ L i, ContDiffAt ℝ ∞ (p i) z) ∧
      {x ∈ G | f x = y} = ⋃ i, p i '' L i := by
  classical
  let K := {x ∈ G | f x = y}
  have hk : IsCompact K :=
    compact_level hg (fun x hx => (hf x hx).continuousAt.continuousWithinAt) y
  have hp (x : K) : ∃ (V : Set E) (p : D → E) (L : Set D),
      IsOpen V ∧ x.val ∈ V ∧ IsCompact L ∧ (∀ z ∈ L, ContDiffAt ℝ ∞ p z) ∧
        K ∩ V ⊆ p '' L ∧ p '' L ⊆ K := by
    obtain ⟨e,he,hx,hc⟩ := product_chart_at (hf _ x.property.1)
      (hr _ x.property.1 x.property.2) hd
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds hx)
    let T := K ∩ closedBall x.val r
    let P (z : E) := (e z).2
    let p := e.symm ∘ Prod.mk y
    have hts : T ⊆ e.source := inter_subset_right.trans hs
    have ht : IsCompact T := hk.inter_right isClosed_closedBall
    have he' (z : E) (hz : z ∈ T) : (y,P z) = e z :=
      Prod.ext ((he z).trans hz.1.2).symm rfl
    have ht' (z : E) (hz : z ∈ T) : p (P z) = z := by
      rw [show p (P z) = e.symm (y,P z) from rfl,he' z hz,e.left_inv (hts hz)]
    refine ⟨ball x.val r,p,P '' T,isOpen_ball,mem_ball_self hr,
      ht.image_of_continuousOn ((e.continuousOn.mono hts).snd),?_,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      have h : ContDiffAt ℝ ∞ e.symm (y,P z) := by
        rw [he' z hz]
        exact (hc z (hts hz) (hf _ hz.1.1)).2
      exact h.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    · rintro z ⟨hz,hb⟩
      have h : z ∈ T := ⟨hz,ball_subset_closedBall hb⟩
      exact ⟨P z,⟨z,h,rfl⟩,ht' z h⟩
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [ht' z hz]
      exact hz.1
  choose V p L hv hx hl ha hb hc using hp
  obtain ⟨J,hJ⟩ := hk.elim_finite_subcover V hv
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  refine ⟨↥J,inferInstance,fun i => p i.val,fun i => L i.val,fun i => ⟨hl _,ha _⟩,?_⟩
  apply Subset.antisymm
  · intro x hx'
    obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp (hJ hx')
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hb i ⟨hx',hv⟩⟩
  exact iUnion_subset fun i => hc i.val

end TwoLink.External.Sard
