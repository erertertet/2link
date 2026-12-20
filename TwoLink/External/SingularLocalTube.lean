module

public import TwoLink.External.SingularLocalTop
public import TwoLink.External.SingularCutTube

/-!
# The relative class of a tubular neighborhood

For an open tube around an embedded two-sphere, the relative group with
support on the core is infinite cyclic. A relative cycle generating at
one point of the core already generates with support on the whole core.
Consequently all images of shell classes are multiples of its boundary.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Local

open Set Topology Function
open Ambient (H)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {K : Set X}
  {a b : Chain n X}

theorem δ_fill {x : H (n+1) ↥Kᶜ} (h : Ambient.push (n+1) (.subtypeVal _) x = 0) :
    ∃ z : Cyc (n+2) K, δ (n+1) K z = x := by
  obtain ⟨v,hv⟩ := represented x
  obtain ⟨w,hw⟩ := (hv.push (.subtypeVal _)).zero_iff.mp h
  have hc : w ∈ Cyc (n+2) K := by
    apply External.Diag.mem_relative.mpr
    rw [hw]
    exact Inside.included v
  exact ⟨⟨w,hc⟩,δ_eq _ _ hw.symm hv⟩

lemma bdy_of_δ_zero [Subsingleton (H (n+1) X)] (z : Cyc (n+1) K)
    (h : δ n K z = 0) : z.val ∈ Bdy (n+1) K := by
  obtain ⟨v,hv,he⟩ := (δ_zero_iff z).mp h
  let a : Cycles n X := ⟨z.val-v,by change d n (z.val-v) = 0; rw [map_sub,he,sub_self]⟩
  obtain ⟨w,hw⟩ := (represents_class a).zero_iff.mp (Subsingleton.elim _ _)
  exact bdy_iff.mpr ⟨w,by rw [hw]; change Inside Kᶜ (z.val - (z.val-v))
                          rwa [sub_sub_cancel]⟩

theorem Generator.of_complement [Subsingleton (H (n+2) X)] [Subsingleton (H (n+1) X)]
    (e : ℤ ≃+ H (n+1) ↥Kᶜ) : ∃ a : Chain (n+2) X, Generator K a := by
  obtain ⟨z,hz⟩ := δ_fill (K := K) (x := e 1) (Subsingleton.elim _ _)
  refine ⟨z.val,z.property,?_,?_⟩
  · intro v hv
    let w : Cyc (n+2) K := ⟨v,hv⟩
    let k := e.symm (δ (n+1) K w)
    refine ⟨k,bdy_of_δ_zero (w - k • z) ?_⟩
    rw [map_sub,map_zsmul,hz,← map_zsmul,zsmul_eq_mul,mul_one,Int.cast_id,
      e.apply_symm_apply,sub_self]
  intro k hk
  have h := δ_bdy (k • z) hk
  rw [map_zsmul,hz,← map_zsmul,zsmul_eq_mul,mul_one,Int.cast_id] at h
  exact e.injective (h.trans (map_zero e).symm)

theorem Generator.of_point (ha : Generator K a) (hb : b ∈ Cyc n K) {x : X} (hx : x ∈ K)
    (hg : Generator {x} b) : Generator K b := by
  obtain ⟨k,hk⟩ := ha.spans _ hb
  have h := singleton_subset_iff.mpr hx
  obtain ⟨r,hr⟩ := hg.spans a (cyc_mono h ha.cyc)
  have he : r * k = 1 := hg.unique (Generator.multiply hr (bdy_mono h hk))
    (by rw [one_smul,sub_self]; exact zero_mem _)
  let u := Units.mkOfMulEqOne k r ((mul_comm k r).trans he)
  exact (ha.signed u).congr hk

theorem Generator.boundary {z : Cyc (n+2) K} (hg : Generator K z.val)
    {x : H (n+1) ↥Kᶜ} (h : Ambient.push (n+1) (.subtypeVal _) x = 0) :
    ∃ k : ℤ, x = k • δ (n+1) K z := by
  obtain ⟨w,rfl⟩ := δ_fill h
  obtain ⟨k,hk⟩ := hg.spans _ w.property
  have e := δ_bdy (w - k • z) hk
  rw [map_sub,map_zsmul] at e
  exact ⟨k,sub_eq_zero.mp e⟩

open Cut

lemma tube_above {k : ℕ} (hk : 2 < k) : Subsingleton (H k (S × Cut.E)) := by
  have := sphere_above hk
  exact (induced k (product_inclusion S (0 : Cut.E))).symm.injective.subsingleton

lemma tube_kernel {t : C(S × Cut.E,X)} (ht : IsOpenEmbedding t) :
    range punctured = (t ⁻¹' range (core t))ᶜ := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩ ⟨u,hu⟩
    exact y.property (congrArg Prod.snd (ht.injective hu)).symm
  intro h
  have hy : z.2 ≠ 0 := fun e => h ⟨z.1,congrArg t (Prod.ext rfl e.symm)⟩
  exact ⟨(z.1,⟨z.2,hy⟩),rfl⟩

theorem tube_generator [T2Space X] {t : C(S × Cut.E,X)} (ht : IsOpenEmbedding t) :
    ∃ a : Chain 5 X, Generator (range (core t)) a := by
  let K := range (core t)
  have he : IsEmbedding punctured := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let e : (S × Punctured) ≃ₜ ↥(t ⁻¹' K)ᶜ :=
    he.toHomeomorph.trans (Homeomorph.setCongr (tube_kernel ht))
  let f := ((ContinuousMap.HomotopyEquiv.refl S).prodCongr radial).trans e.toHomotopyEquiv
  have := tube_above (k:=4) (by decide)
  have := tube_above (k:=5) (by decide)
  obtain ⟨a,ha⟩ := Generator.of_complement (n:=3) (K:=t ⁻¹' K)
    (shell_top.trans (induced 4 f))
  have hr : K ⊆ range t := by rintro _ ⟨u,rfl⟩; exact ⟨(u,0),rfl⟩
  exact ⟨_,Generator.of_openEmbedding ht (isCompact_range (core t).continuous).isClosed hr ha⟩

theorem tube_multiple [T2Space X] {t : C(S × Cut.E,X)} (ht : IsOpenEmbedding t)
    (z : Cyc 5 (range (core t))) {x : X} (hx : x ∈ range (core t)) (hz : Generator {x} z.val)
    (l : C(S × S,↥(range (core t))ᶜ)) (hl : ∀ p, (l p).val = t (p.1,p.2.val))
    (y : H 4 (S × S)) :
    ∃ k : ℤ, Ambient.push 4 l y = k • δ 4 _ z := by
  obtain ⟨a,ha⟩ := tube_generator ht
  apply Generator.boundary (ha.of_point z.property hx hz)
  have he : (ContinuousMap.subtypeVal _).comp l = t.comp rim := ContinuousMap.ext hl
  rw [← Ambient.push_comp,he,Ambient.push_comp]
  have := tube_above (k:=4) (by decide)
  rw [Subsingleton.elim (Ambient.push 4 rim y) 0,map_zero]

end TwoLink.Singular.Local
