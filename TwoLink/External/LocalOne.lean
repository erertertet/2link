module

public import TwoLink.External.LocalCochain
public import TwoLink.External.VKTransport

/-!
# Integrating a local cocycle

The integral of a local cocycle is multiplicative under concatenation
and respects homotopies relative to endpoints. On a simply connected
open image, integrating from a fixed starting point gives a primitive.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LocalCochain

open Set Filter Topology

variable {X Y G B : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [AddCommGroup B]

def Flat (a : X → X → G) : Prop :=
  ∀ p, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, a y z * a x y = a x z

/-- An integral recovers the prescribed endpoint values on small paths. -/
def Integrates (T : VK.Transport X G) (a : X → X → G) : Prop :=
  ∀ p, ∃ U ∈ 𝓝 p, ∀ {x y : X} (γ : Path x y), Set.range γ ⊆ U → T.val γ = a x y

theorem Flat.integral {a : X → X → G} (h : Flat a) :
    ∃ T : VK.Transport X G, Integrates T a := by
  choose U hU e using h
  obtain ⟨T,hT⟩ := VK.transport_of_local (fun p => interior (U p)) (fun _ => isOpen_interior)
    (fun p => ⟨p,mem_interior_iff_mem_nhds.mpr (hU p)⟩) a
    (fun p x hx y hy z hz => e p x (interior_subset hx) y (interior_subset hy)
      z (interior_subset hz))
  exact ⟨T,fun p => ⟨_,isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hU p)),hT p⟩⟩

lemma local_join [LocallyPathConnectedSpace X] {p : X} {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, ∃ γ : Path x y, range γ ⊆ U := by
  have hp := mem_interior_iff_mem_nhds.mpr hU
  refine ⟨pathComponentIn (interior U) p,
    (isOpen_interior.pathComponentIn p).mem_nhds (mem_pathComponentIn_self hp),?_⟩
  intro x hx y hy
  obtain ⟨q,hq⟩ := (isPathConnected_pathComponentIn hp).joinedIn _ hx _ hy
  exact ⟨q,range_subset_iff.mpr (fun t => interior_subset (pathComponentIn_subset (hq t)))⟩

lemma Integrates.identify [LocallyPathConnectedSpace X] {a d : X → X → G}
    {T : VK.Transport X G} (ha : Integrates T a) (hd : Integrates T d) (p : X) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, a x y = d x y := by
  obtain ⟨U,hU,hu⟩ := ha p
  obtain ⟨V,hV,hv⟩ := hd p
  obtain ⟨W,hW,w⟩ := local_join (inter_mem hU hV)
  refine ⟨W,hW,fun x hx y hy => ?_⟩
  obtain ⟨q,hq⟩ := w _ hx _ hy
  exact (hu q (hq.trans inter_subset_left)).symm.trans (hv q (hq.trans inter_subset_right))

lemma flat_of_primitive {s : Set X} {d : X → X → B}
    (hd : Primitive s 0 d) {f : Y → X} (hf : Continuous f) (hs : ∀ y, f y ∈ s) :
    Flat (fun x y => Multiplicative.ofAdd (d (f x) (f y))) := by
  intro p
  obtain ⟨U,hU,e⟩ := hd _ (hs p)
  refine ⟨_,hf.continuousAt.preimage_mem_nhds hU,fun x hx y hy z hz => ?_⟩
  have h : d (f x) (f y) + d (f y) (f z) - d (f x) (f z) = 0 :=
    e (f x) hx (f y) hy (f z) hz
  exact congrArg Multiplicative.ofAdd ((add_comm _ _).trans (sub_eq_zero.mp h))

theorem one_of_openEmbedding [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y]
    {f : Y → X} (hf : IsOpenEmbedding f) : One (range f) B := by
  intro d hd
  obtain ⟨T,hT⟩ := (flat_of_primitive hd hf.continuous mem_range_self).integral
  obtain ⟨o⟩ := (inferInstance : Nonempty Y)
  let path := PathConnectedSpace.somePath o
  let F : Y → B := fun x => (T.val (path x)).toAdd
  refine ⟨Function.extend f F 0,?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨U,hU,e⟩ := hT p
  obtain ⟨V,hV,h⟩ := local_join hU
  refine ⟨f '' V,hf.image_mem_nhds.mpr hV,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨γ,hγ⟩ := h _ hx _ hy
  have he := T.homotopic (SimplyConnectedSpace.paths_homotopic ((path x).trans γ) (path y))
  rw [T.trans,e γ hγ] at he
  rw [hf.injective.extend_apply,hf.injective.extend_apply]
  exact eq_sub_of_add_eq (show d (f x) (f y) + F x = F y from congrArg Multiplicative.toAdd he)

end TwoLink.External.LocalCochain
