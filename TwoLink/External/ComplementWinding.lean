module

public import TwoLink.External.ComplementSecond

/-!
# Independent integral winding numbers for every component

Give each punctured tube an abelian transport. Its edge values extend
arbitrarily to a cochain on the ambient sphere. The coboundary is zero
on the overlap, so descent produces a correction whose restriction to
each full tube is itself a coboundary in degree one. Subtracting that
correction realizes the prescribed monodromies on the complement.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Topology Filter LocalCochain TwoLink.Algebra
open Path.Homotopic.Quotient renaming mk → pathClass

variable {A : Type} [AddCommGroup A]

namespace VK.Transport

/-- For abelian coefficients, changing the basepoint does not affect
the image of a loop under transport. -/
lemma loop_mem {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {G : Type} [CommGroup G] (S : VK.Transport X G) (x : X)
    {y : X} (q : Path y y) : S.val q ∈ (S.representation x).range := by
  let r := PathConnectedSpace.somePath x y
  refine ⟨FundamentalGroup.fromPath (pathClass ((r.trans q).trans r.symm)),?_⟩
  change S.val ((r.trans q).trans r.symm) = _
  rw [S.trans,S.trans,S.symm,mul_comm (S.val q),inv_mul_cancel_left]

end VK.Transport

namespace ProductTube

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L)

lemma extend_edges_to_sphere (v : Fin m → Overlap → Overlap → Multiplicative A)
    (hv : ∀ i, Flat (v i)) :
    ∃ d : Sphere 4 → Sphere 4 → A,
      (∀ i x y, d (T.overlap i x) (T.overlap i y) = (v i x y).toAdd) ∧
      Primitive (L.carrierᶜ ∩ T.tubes) 0 d := by
  obtain ⟨d,hd⟩ := extend_edges T.overlap (fun i => (T.overlap_open i).injective)
    T.overlap_disjoint (fun i x y => (v i x y).toAdd)
  refine ⟨d,hd,fun p hp => ?_⟩
  obtain ⟨i,u,hu⟩ := T.overlap_cover ⟨p,hp.1⟩ hp.2
  have e : T.overlap i u = p := congrArg Subtype.val hu
  rw [← e]
  obtain ⟨U,hU,h⟩ := hv i u
  refine ⟨_,(T.overlap_open i).image_mem_nhds.mpr hU,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  rw [δ,hd,hd,hd,add_comm,← toAdd_mul,h _ hx _ hy _ hz,sub_self]
  rfl

/-- The correction is exact in each full tube. -/
lemma correction (d : Sphere 4 → Sphere 4 → A)
    (hd : Primitive (L.carrierᶜ ∩ T.tubes) 0 d) :
    ∃ b : Sphere 4 → Sphere 4 → A, Primitive L.carrierᶜ 0 (d - b) ∧
      ∀ i, ∃ f : Sphere 4 → A, ∀ p ∈ range (T.tubeMap i),
        ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, b x y = f y - f x := by
  have hc : Closed L.carrierᶜ (δ d) := fun _ _ => ⟨_,univ_mem,tetra_δ _ d⟩
  obtain ⟨b,hb,h⟩ := descend sphere_four (isOpen_complement L) T.open_tubes T.cover hc hd
  refine ⟨b,?_,fun i => ?_⟩
  · intro x hx
    obtain ⟨U,hU,k⟩ := hb x hx
    refine ⟨U,hU,fun u hu v hv w hw => ?_⟩
    rw [δ_sub,k _ hu _ hv _ hw,sub_self]
    rfl
  · have := simplyConnected_tube
    have : LocallyPathConnectedSpace (Sphere 4) :=
      ChartedSpace.locallyPathConnectedSpace (E 4) (Sphere 4)
    have := (T.tubeOpen i).locallyPathConnectedSpace
    exact one_of_openEmbedding (T.tubeOpen i) b
      (fun p hp => h p (mem_iUnion.mpr ⟨i,hp⟩))

include T in
theorem extend_monodromy (hm : 2 ≤ m) (x : L.Complement) (y : Overlap)
    (φ : Fin m → FundamentalGroup Overlap y →* Multiplicative A) :
    ∃ ψ : L.LinkGroup x →* Multiplicative A, ∀ i g, φ i g ∈ ψ.range := by
  let : ChartedSpace (E 4) Overlap := T.overlapCharts ⟨0,by omega⟩
  have : LocallyPathConnectedSpace Overlap := ChartedSpace.locallyPathConnectedSpace (E 4) Overlap
  have := pathConnected_overlap
  have := T.connected hm
  choose V hV using fun i => VK.Transport.realize (φ i)
  choose v hv using fun i => edges (chart_neighborhood (d := 4)) (V i)
  obtain ⟨d,hd,hd'⟩ := T.extend_edges_to_sphere v (fun i => (hv i).flat)
  obtain ⟨b,hb,hb'⟩ := T.correction d hd'
  obtain ⟨S,hS⟩ := (flat_of_primitive hb
    (continuous_subtypeVal (p := fun x => x ∈ L.carrierᶜ)) (fun p => p.property)).integral
  refine ⟨S.representation x,fun i g => ?_⟩
  obtain ⟨f,hf⟩ := hb' i
  let l := fun p => Multiplicative.ofAdd (-f (T.overlap i p))
  have eq {u w : Overlap} (q : Path u w) :
      (S.pull (T.overlapMap i)).val q = ((V i).gauge l).val q := by
    apply (hS.pull (T.overlapMap i)).unique ((hv i).gauge l)
    intro p
    obtain ⟨U,hU,h⟩ := hf (T.overlap i p) ⟨punctured p,rfl⟩
    refine ⟨_,(T.overlap_open i).continuous.continuousAt.preimage_mem_nhds hU,
      fun r hr s hs => ?_⟩
    apply Multiplicative.toAdd.injective
    change d (T.overlap i r) (T.overlap i s) - b (T.overlap i r) (T.overlap i s) =
      -f (T.overlap i s) + (v i r s).toAdd + - -f (T.overlap i r)
    rw [h _ hr _ hs,hd]
    abel
  rw [← hV i g]
  change (V i).classVal g.toPath ∈ _
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [← hq]
  have h : S.val (q.map (T.overlapMap i).continuous) = (V i).val q := by
    change (S.pull (T.overlapMap i)).val q = _
    rw [eq]
    change l y * (V i).val q * (l y)⁻¹ = _
    rw [mul_comm (l y),mul_inv_cancel_right]
  change (V i).val q ∈ _
  exact h ▸ S.loop_mem x (q.map (T.overlapMap i).continuous)

include T in
theorem winding (hm : 2 ≤ m) (x : L.Complement) :
    ∃ ψ : L.LinkGroup x →* Multiplicative (Fin m → ℤ), Function.Surjective ψ := by
  have := pathConnected_overlap
  obtain ⟨y⟩ := (inferInstance : Nonempty Overlap)
  let inc : Fin m → ℤ →+ (Fin m → ℤ) := fun i =>
    ⟨⟨fun n => Pi.single i n,Pi.single_zero i⟩,Pi.single_add (f := fun _ : Fin m => ℤ) i⟩
  obtain ⟨ψ,hψ⟩ := T.extend_monodromy hm x y
    (fun i => (inc i).toMultiplicative.comp (angular y).toMonoidHom)
  refine ⟨ψ,fun z => ?_⟩
  have h (i : Fin m) : Multiplicative.ofAdd (Pi.single i (z.toAdd i) : Fin m → ℤ) ∈ ψ.range := by
    obtain ⟨g,hg⟩ := (angular y).surjective (Multiplicative.ofAdd (z.toAdd i))
    have k := hψ i g
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,hg] at k
    exact k
  have mem := ψ.range.prod_mem (t := Finset.univ) (fun i _ => h i)
  rw [← ofAdd_sum, Finset.univ_sum_single] at mem
  exact mem

include T in
/-- The integral characters force every normally generating tuple of
the right size to be an integral basis after abelianization. -/
theorem basis (hm : 2 ≤ m) {x : L.Complement} {μ : Fin m → L.LinkGroup x}
    (hn : Subgroup.normalClosure (Set.range μ) = ⊤) : AbelianBasis μ := by
  obtain ⟨ψ,hψ⟩ := T.winding hm x
  refine basis_of_abelian_surjection hn (Group.Abelianization.lift ψ) (fun z => ?_)
  obtain ⟨g,rfl⟩ := hψ z
  exact ⟨Group.Abelianization.of g,Group.Abelianization.lift_apply_of ψ g⟩

include T in
theorem meridional (hm : 2 ≤ m) (x : L.Complement) :
    Meridional m (L.LinkGroup x) := by
  have := T.connected hm
  obtain ⟨μ,hμ⟩ := normalGenerators_of_tube T hm x
  exact ⟨fg_of_exterior L (T.compactCore x) x,⟨μ,hμ,T.basis hm hμ⟩,T.group_h₂ hm x⟩

end ProductTube

/-- The full complement input needs only a product tubular neighborhood. -/
theorem complementFacts_of_product
    (tubes : ∀ (m : ℕ), 2 ≤ m → ∀ L : TwoLink m, Nonempty (ProductTube L)) :
    ComplementFacts := by
  intro m hm L
  obtain ⟨T⟩ := tubes m hm L
  obtain ⟨x⟩ := complement_nonempty hm L
  exact ⟨x,T.meridional hm x⟩

end TwoLink.External
