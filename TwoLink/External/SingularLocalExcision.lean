module

public import TwoLink.External.SingularLocalPatch

/-!
# Excision for closed supports

An open embedding whose image contains K induces a bijection on
relative homology with support in K. We give the two directions on
chains, so that particular representatives may be kept throughout.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Local

open Set Topology Function External.Diag

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {K U : Set Y} {a : Chain n X} {b : Chain n Y} {f : C(X,Y)}

private lemma divide (hu : IsOpen U) (hk : IsClosed K) (hku : K ⊆ U) (b : Chain n Y) :
    ∃ t u v, Inside U u ∧ Inside Kᶜ v ∧ iter n t b = u + v := by
  have h : Inside (U ∪ Kᶜ) b := by
    rw [union_comm,compl_subset_iff_union.mp (show Kᶜᶜ ⊆ U from by rwa [compl_compl])]
    exact whole b
  exact (split_small hu hk.isOpen_compl h).exists

theorem localize (hu : IsOpen U) (hk : IsClosed K) (hku : K ⊆ U) (hb : b ∈ Cyc n K) :
    ∃ c, Inside U c ∧ c ∈ Cyc n K ∧ b-c ∈ Bdy n K := by
  obtain ⟨t,c,v,hc,hv,he⟩ := divide hu hk hku b
  have h : b - c ∈ Bdy n K := by
    rw [show b-c = b - iter n t b + v by rw [he]; abel]
    exact (Bdy n K).add_mem (bdy_iter hb t) (bdy_off hv)
  exact ⟨c,hc,cyc_congr hb h,h⟩

theorem localize_bdy (hu : IsOpen U) (hk : IsClosed K) (hku : K ⊆ U)
    (hs : Inside U b) (hb : b ∈ Bdy n K) : b ∈ bounds n Kᶜ U := by
  obtain ⟨w,hw⟩ := bdy_iff.mp hb
  obtain ⟨t,c,v,hc,hv,he⟩ := divide hu hk hku w
  have h : iter n t b ∈ bounds n Kᶜ U := by
    refine mem_bounds.mpr ⟨iter_inside hs _,c,hc,?_⟩
    have eq := iter_inside hw t
    rw [map_sub,← d_iter,he,map_add] at eq
    convert eq.add hv.boundary using 1
    abel
  rw [← sub_add_cancel b (iter n t b)]
  exact (bounds n Kᶜ U).add_mem (class_iter ⟨hs,bdy_cyc hb⟩ t) h

lemma inside_push (f : C(X,Y)) (h : Inside (f ⁻¹' U) a) : Inside U (push n f a) := by
  apply On.push_of
  rintro σ hσ _ ⟨x,rfl⟩
  exact h σ hσ (mem_range_self x)

lemma inside_of_push (hf : Injective f) (h : Inside U (push n f a)) :
    Inside (f ⁻¹' U) a := by
  have eq : push n f = Finsupp.mapDomain.addMonoidHom (fun σ => f.comp σ) := by
    apply chain_ext
    intro σ
    rw [push_single,Finsupp.mapDomain.addMonoidHom_apply,single,single,Finsupp.mapDomain_single]
  have hinj : Injective (fun σ : Simplex n X => f.comp σ) :=
    fun _ _ he => ContinuousMap.ext fun x => hf (ContinuousMap.congr_fun he x)
  intro σ hσ
  have hs : f.comp σ ∈ (push n f a).support := by
    rw [eq,Finsupp.mapDomain.addMonoidHom_apply,Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply' univ a (subset_univ _) hinj.injOn (mem_univ σ)]
    exact Finsupp.mem_support_iff.mp hσ
  rintro _ ⟨x,rfl⟩
  exact h _ hs (mem_range_self x)

lemma push_inside (f : C(X,Y)) (a : Chain n X) : Inside (range f) (push n f a) :=
  inside_push f (fun _ _ _ _ => mem_range_self _)

lemma lift_inside (hf : IsEmbedding f) (h : Inside (range f) b) :
    ∃ a, push n f a = b := by
  obtain ⟨z,rfl⟩ := h.lift
  let e := hf.toHomeomorph
  have he : f.comp e.symm.toContinuousMap = ContinuousMap.subtypeVal (range f) :=
    ContinuousMap.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  exact ⟨push n e.symm.toContinuousMap z,by rw [← push_comp,he]⟩

lemma cyc_push (f : C(X,Y)) (ha : a ∈ Cyc n (f ⁻¹' K)) : push n f a ∈ Cyc n K := by
  cases n with
  | zero => trivial
  | succ n =>
    apply mem_relative.mpr
    rw [d_push]
    exact inside_push f (mem_relative.mp ha)

lemma cyc_of_push (hf : Injective f) (ha : push n f a ∈ Cyc n K) : a ∈ Cyc n (f ⁻¹' K) := by
  cases n with
  | zero => trivial
  | succ n =>
    have h := mem_relative.mp ha
    rw [d_push] at h
    exact mem_relative.mpr (inside_of_push hf h)

lemma bdy_push (f : C(X,Y)) (ha : a ∈ Bdy n (f ⁻¹' K)) : push n f a ∈ Bdy n K := by
  obtain ⟨w,hw⟩ := bdy_iff.mp ha
  refine bdy_iff.mpr ⟨push _ f w,?_⟩
  rw [d_push,← map_sub]
  exact inside_push f hw

theorem excision_inj (hf : IsOpenEmbedding f) (hk : IsClosed K) (hr : K ⊆ range f)
    (ha : push n f a ∈ Bdy n K) : a ∈ Bdy n (f ⁻¹' K) := by
  obtain ⟨_,w,hw,h⟩ := mem_bounds.mp
    (localize_bdy hf.isOpen_range hk hr (push_inside f _) ha)
  obtain ⟨z,rfl⟩ := lift_inside hf.toIsEmbedding hw
  rw [d_push,← map_sub] at h
  exact bdy_iff.mpr ⟨z,inside_of_push hf.injective h⟩

theorem excision_surj (hf : IsOpenEmbedding f) (hk : IsClosed K) (hr : K ⊆ range f)
    (hb : b ∈ Cyc n K) :
    ∃ a, a ∈ Cyc n (f ⁻¹' K) ∧ b - push n f a ∈ Bdy n K := by
  obtain ⟨c,hc,hz,h⟩ := localize hf.isOpen_range hk hr hb
  obtain ⟨a,rfl⟩ := lift_inside hf.toIsEmbedding hc
  exact ⟨a,cyc_of_push hf.injective hz,h⟩

theorem Upper.of_openEmbedding (hf : IsOpenEmbedding f) (hk : IsClosed K) (hr : K ⊆ range f)
    (h : Upper n (f ⁻¹' K)) : Upper n K := by
  intro m hm b hb
  obtain ⟨a,ha,he⟩ := excision_surj hf hk hr hb
  rw [← sub_add_cancel b (push m f a)]
  exact (Bdy m K).add_mem he (bdy_push f (h m hm ha))

end TwoLink.Singular.Local
