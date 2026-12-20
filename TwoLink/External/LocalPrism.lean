module

public import TwoLink.External.LocalCochain

/-!
# Transport of local two-cocycles along a contraction

The three tetrahedra subdividing a triangular prism give the change
in the primitive. Compactness of the domain makes the comparison valid
on one time neighborhood at a time. Connectedness of the interval then
propagates exactness.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LocalCochain

open Set Filter Topology
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [AddCommGroup B]
variable {s : Set X} {c : X → X → X → B}

def pull (c : X → X → X → B) (f : X → X) : X → X → X → B :=
  fun x y z => c (f x) (f y) (f z)

def prism (c : X → X → X → B) (f g : X → X) : X → X → B :=
  fun x y => c (f x) (g x) (g y) - c (f x) (f y) (g y)

omit [TopologicalSpace X] in
lemma prism_eq {f g : X → X} {U : Set X} (h : Tetra U c)
    {x y z : X} (a : f x ∈ U) (b : f y ∈ U) (d : f z ∈ U)
    (a' : g x ∈ U) (b' : g y ∈ U) (d' : g z ∈ U) :
    δ (prism c f g) x y z = pull c g x y z - pull c f x y z := by
  have e₁ := eq_sub_of_add_eq (h _ a _ a' _ b' _ d')
  have e₂ := eq_sub_of_add_eq (h _ a _ b _ b' _ d')
  have e₃ := eq_sub_of_add_eq' (h _ a _ b _ d _ d')
  simp only [δ,prism,pull]
  rw [e₁,e₂,e₃]
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel

def Close (s : Set X) (c : X → X → X → B) (f g : X → X) : Prop :=
  ∀ x ∈ s, ∃ V ∈ 𝓝 x, ∃ U, Tetra U c ∧ MapsTo f V U ∧ MapsTo g V U

lemma Close.symm {f g : X → X} (h : Close s c f g) : Close s c g f := by
  intro x hx
  obtain ⟨V,hV,U,hU,hf,hg⟩ := h x hx
  exact ⟨V,hV,U,hU,hg,hf⟩

lemma Close.transport {f g : X → X} (h : Close s c f g) (hf : Exact s (pull c f)) :
    Exact s (pull c g) := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨b + prism c f g,fun x hx => ?_⟩
  obtain ⟨V,hV,U,hU,p,q⟩ := h x hx
  obtain ⟨W,hW,e⟩ := hb x hx
  refine ⟨V ∩ W,inter_mem hV hW,fun a ha y hy z hz => ?_⟩
  have eq := prism_eq hU (p ha.1) (p hy.1) (p hz.1) (q ha.1) (q hy.1) (q hz.1)
  calc
    _ = δ b a y z + δ (prism c f g) a y z := by simp only [δ,Pi.add_apply]; abel
    _ = _ := by rw [eq,e _ ha.2 _ hy.2 _ hz.2,add_sub_cancel]

/-- Compactness allows simultaneous comparison of the two time slices
around all points, each with its own patch of vertices. -/
theorem close_eventually {K : Set X} (hK : IsCompact K) (hs : s ⊆ K)
    (hc : Closed univ c) {F : I × X → X}
    (hF : ∀ t, ∀ x ∈ K, ContinuousAt F (t,x)) (t : I) :
    ∀ᶠ r in 𝓝 t, Close s c (fun x => F (t,x)) (fun x => F (r,x)) := by
  let good (q : I × X) := ∃ U, Tetra U c ∧ ∃ V ∈ 𝓝 q.2,
    (∀ a ∈ V, F (t,a) ∈ U) ∧ (∀ a ∈ V, F (q.1,a) ∈ U)
  have hsub : ({t} : Set I) ×ˢ K ⊆ interior {q | good q} := by
    rintro ⟨r,x⟩ ⟨e,hx⟩
    change r = t at e
    subst r
    obtain ⟨U,hU,h⟩ := hc (F (t,x)) trivial
    obtain ⟨W,hW,V,hV,hWV⟩ := mem_nhds_prod_iff.mp ((hF t x hx).preimage_mem_nhds hU)
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (mem_nhds_prod_iff.mpr
      ⟨W,hW,interior V,isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV),
        Subset.rfl⟩)
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    exact ⟨U,h,V,mem_interior_iff_mem_nhds.mp hy,
      fun _ ha => hWV ⟨mem_of_mem_nhds hW,ha⟩,fun _ ha => hWV ⟨hr,ha⟩⟩
  obtain ⟨W,V,oW,_,ht,hV,h⟩ := generalized_tube_lemma isCompact_singleton hK
    isOpen_interior hsub
  filter_upwards [oW.mem_nhds (ht (mem_singleton _))] with r hr
  intro x hx
  obtain ⟨U,hU,P,hP,hf,hg⟩ := show good (r,x) from interior_subset (h ⟨hr,hV (hs hx)⟩)
  exact ⟨P,hP,U,hU,fun _ he => hf _ he,fun _ he => hg _ he⟩

theorem exact_of_contraction {K : Set X} (hK : IsCompact K) (hs : s ⊆ K) (os : IsOpen s)
    (hc : Closed univ c) {F : I × X → X} (hF : ∀ t, ∀ x ∈ K, ContinuousAt F (t,x))
    {v : X} (h₀ : ∀ x ∈ s, F (0,x) = v) (h₁ : ∀ x ∈ s, F (1,x) = x) :
    Exact s c := by
  let A := {t : I | Exact s (pull c (fun x => F (t,x)))}
  have cl : IsClopen A := by
    have eq (t : I) : ∀ᶠ r in 𝓝 t, r ∈ A ↔ t ∈ A :=
      (close_eventually hK hs hc hF t).mono fun _ h => ⟨h.symm.transport,h.transport⟩
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht =>
        (eq t).mono fun r hr he => ht (hr.mp he)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (eq t).mono fun r hr => hr.mpr ht
  have z : (0 : I) ∈ A := by
    refine ⟨fun _ _ => c v v v,fun x hx => ⟨s,os.mem_nhds hx,fun a ha y hy b hb => ?_⟩⟩
    simp only [δ,pull,h₀ _ ha,h₀ _ hy,h₀ _ hb,add_sub_cancel_right]
  have one : (1 : I) ∈ A := by rw [cl.eq_univ ⟨0,z⟩]; trivial
  obtain ⟨b,hb⟩ := one
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨U,hU,h⟩ := hb x hx
  refine ⟨U ∩ s,inter_mem hU (os.mem_nhds hx),fun a ha y hy z hz => ?_⟩
  rw [h _ ha.1 _ hy.1 _ hz.1,pull,h₁ _ ha.2,h₁ _ hy.2,h₁ _ hz.2]

end TwoLink.External.LocalCochain
