module

public import TwoLink.External.CircleAtlas
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UrysohnsLemma

/-!
# Moving a circle section along a homotopy

On a compact domain, move the time variable a little on one patch at a
time, using a cutoff supported in the patch. In each move we can keep
one local coordinate fixed. This avoids any need to average directions.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Filter Topology
open scoped unitInterval Classical

structure CircleAtlas (X ι : Type) [TopologicalSpace X] where
  U : ι → Set X
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : ι → ι → X → Circle
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    g i j x * g j k x = g i k x

namespace CircleAtlas

variable {X ι K : Type} [TopologicalSpace X] [TopologicalSpace K]
  (A : CircleAtlas X ι)

/-- Compatible coordinates on the pullback along a map. -/
def Section (f : K → X) : Prop :=
  ∃ b : ι → K → Circle,
    (∀ i x, f x ∈ A.U i → ContinuousAt (b i) x) ∧
    ∀ i j x, f x ∈ A.U i → f x ∈ A.U j → A.g i j (f x) * b j x = b i x

lemma const (v : X) : A.Section (fun _ : K => v) := by
  obtain ⟨i,hi⟩ := A.cover v
  exact ⟨fun j _ => A.g j i v,fun _ _ _ => continuousAt_const,fun j k _ hj hk =>
    A.cocycle _ _ _ _ hj hk hi⟩

lemma step {f h : K → X} (hf : Continuous f) (hh : Continuous h)
    (i : ι) (patch : ∀ x, (f x ∈ A.U i ∧ h x ∈ A.U i) ∨ f =ᶠ[𝓝 x] h)
    (old : A.Section f) : A.Section h := by
  obtain ⟨b,hb,bc⟩ := old
  let W := f ⁻¹' A.U i ∩ h ⁻¹' A.U i
  have hW : IsOpen W := ((A.isOpen i).preimage hf).inter ((A.isOpen i).preimage hh)
  let d := fun j x => if x ∈ W then A.g j i (h x) * b i x else b j x
  refine ⟨d,?_,?_⟩
  · intro j x hx
    by_cases hw : x ∈ W
    · have cg := (A.cont j i).continuousAt (((A.isOpen j).inter (A.isOpen i)).mem_nhds
        (show h x ∈ _ from ⟨hx,hw.2⟩))
      have e : (fun y => A.g j i (h y) * b i y) =ᶠ[𝓝 x] d j := by
        filter_upwards [hW.mem_nhds hw] with y hy
        exact (ite_eq_left hy).symm
      exact ((cg.comp hh.continuousAt).mul (hb i _ hw.1)).congr e
    · have fe := (patch x).resolve_left hw
      apply (hb j x (fe.eq_of_nhds.symm ▸ hx)).congr
      filter_upwards [fe,((A.isOpen j).preimage hf).mem_nhds
        (show f x ∈ A.U j from fe.eq_of_nhds.symm ▸ hx)] with y hy hyj
      by_cases h' : y ∈ W
      · simp only [d,ite_eq_left h',← hy]
        exact (bc j i y hyj h'.1).symm
      · exact (ite_eq_right h').symm
  · intro j k x hj hk
    by_cases hw : x ∈ W
    · simp only [d,ite_eq_left hw,← mul_assoc,A.cocycle j k i _ hj hk hw.2]
    · have e := ((patch x).resolve_left hw).eq_of_nhds
      simp only [d,ite_eq_right hw,← e]
      exact bc j k x (e.symm ▸ hj) (e.symm ▸ hk)

open Set.Icc

private lemma interval_small {V : Set I} {t : I} (h : V ∈ 𝓝 t) :
    ∀ᶠ u in 𝓝 t, uIcc t u ⊆ V := by
  let f : I × I → I := fun p => convexComb t p.1 p.2
  have hf : Continuous f := continuous_convexComb_prod.comp
    (continuous_const.prodMk continuous_id)
  have sub : {t} ×ˢ (univ : Set I) ⊆ f ⁻¹' interior V := by
    rintro ⟨s,r⟩ ⟨hs,_⟩
    change convexComb t s r ∈ interior V
    rw [show s = t from hs,convexComb_eq]
    exact mem_interior_iff_mem_nhds.mpr h
  obtain ⟨U,W,hU,_,ht,hW,e⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.preimage hf) sub
  filter_upwards [hU.mem_nhds (ht (mem_singleton _))] with u hu
  rw [← Path.range_subpathAux]
  rintro _ ⟨r,rfl⟩
  exact interior_subset (e (a := (u,r)) ⟨hu,hW (mem_univ _)⟩)

private lemma cutoff [T4Space K] {x : K} {U : Set K} (hu : U ∈ 𝓝 x) :
    ∃ r : C(K,I), {y | r y = 1} ∈ 𝓝 x ∧ ∀ y, y ∈ U ∨ ∀ᶠ z in 𝓝 y, r z = 0 := by
  obtain ⟨V,hV,v,h⟩ := normal_exists_closure_subset (isClosed_singleton (X := K) (x := x))
    isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hu))
  obtain ⟨W,hW,w,k⟩ := normal_exists_closure_subset (isClosed_singleton (X := K) (x := x)) hV v
  obtain ⟨r,hr,hr',hi⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.mpr k)
  refine ⟨⟨fun y => ⟨r y,hi y⟩,r.continuous.subtype_mk _⟩,
    mem_of_superset (hW.mem_nhds (w (mem_singleton _))) (fun _ hy =>
      Subtype.ext (hr' (subset_closure hy))),fun y => ?_⟩
  by_cases hy : y ∈ closure V
  · exact Or.inl (interior_subset (h hy))
  right
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
  exact Subtype.ext (hr (compl_subset_compl.mpr subset_closure hz))


variable [T4Space K] [CompactSpace K]

/-- Change a time function to a prescribed time on a given part of
the domain, preserving all points where it already has that value. -/
private def CanMove (H : I × K → X) (t u : I) (s : Set K) : Prop :=
  ∀ v ∈ uIcc t u, ∀ f : K → I, Continuous f → (∀ x, f x ∈ uIcc t u) →
    A.Section (fun x => H (f x,x)) →
    ∃ h : K → I, Continuous h ∧ (∀ x, h x ∈ uIcc t u) ∧
      (∀ x, x ∈ s ∨ f x = v → h x = v) ∧ A.Section (fun x => H (h x,x))

private theorem local_move (H : I × K → X) (hc : Continuous H) (t : I) :
    ∀ᶠ u in 𝓝 t, A.CanMove H t u univ := by
  apply (isCompact_univ (X := K)).induction_on
    (p := fun s => ∀ᶠ u in 𝓝 t, A.CanMove H t u s)
  · exact Eventually.of_forall fun _ _ _ f hf hfr h =>
      ⟨f,hf,hfr,fun _ hx => hx.resolve_left (notMem_empty _),h⟩
  · intro s r hsr h
    filter_upwards [h] with u hu
    intro v hv f hf hfr k
    obtain ⟨g,hg,hgr,e,kg⟩ := hu v hv f hf hfr k
    exact ⟨g,hg,hgr,fun _ hx => e _ (hx.imp_left (@hsr _)),kg⟩
  · intro s r hs hr
    filter_upwards [hs,hr] with u h₁ h₂
    intro v hv f hf hfr k
    obtain ⟨g,hg,hgr,e,kg⟩ := h₁ v hv f hf hfr k
    obtain ⟨l,hl,hlr,e',kl⟩ := h₂ v hv g hg hgr kg
    refine ⟨l,hl,hlr,fun x hx => e' _ ?_,kl⟩
    rcases hx with (h | h) | h
    · exact Or.inr (e x (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (e x (Or.inr h))
  · intro x _
    obtain ⟨i,hi⟩ := A.cover (H (t,x))
    obtain ⟨V,hV,W,hW,e⟩ := mem_nhds_prod_iff.mp (((A.isOpen i).preimage hc).mem_nhds hi)
    obtain ⟨r,hr,hr'⟩ := cutoff hW
    refine ⟨_,mem_nhdsWithin_of_mem_nhds hr,?_⟩
    filter_upwards [interval_small hV] with u hu
    intro v hv f hf hfr k
    let g (y : K) := convexComb (f y) v (r y)
    have hg : Continuous g :=
      continuous_convexComb_prod.comp (hf.prodMk (continuous_const.prodMk r.continuous))
    have hgr (y : K) : g y ∈ uIcc t u := by
      apply uIcc_subset_uIcc (hfr y) hv
      rw [← Path.range_subpathAux]
      exact ⟨r y,rfl⟩
    refine ⟨g,hg,hgr,?_,?_⟩
    · intro y hy
      rcases hy with hy | hy
      · exact (show g y = _ by simp only [g,show r y = 1 from hy,convexComb_one])
      · simp only [g,hy,convexComb_eq]
    apply A.step (hc.comp (hf.prodMk continuous_id)) (hc.comp (hg.prodMk continuous_id)) i _ k
    intro y
    rcases hr' y with hy | hy
    · exact Or.inl ⟨e (a := (f y,y)) ⟨hu (hfr y),hy⟩,e (a := (g y,y)) ⟨hu (hgr y),hy⟩⟩
    right
    filter_upwards [hy] with z hz
    change H (f z,z) = H (g z,z)
    rw [show g z = f z by simp only [g,hz,convexComb_zero]]

/-- Existence of a section on the pullback is invariant under homotopy
when the parameter space is compact Hausdorff. -/
theorem of_homotopy (H : I × K → X) (hc : Continuous H)
    (start : A.Section (fun x => H (0,x))) : A.Section (fun x => H (1,x)) := by
  let P (t : I) := A.Section (fun x => H (t,x))
  have step' (t : I) : ∀ᶠ u in 𝓝 t, P t ↔ P u := by
    filter_upwards [A.local_move H hc t] with u hu
    have changeTime (a b : I) (ha : a ∈ uIcc t u) (hb : b ∈ uIcc t u) : P a → P b := by
      intro k
      obtain ⟨f,_,_,e,kf⟩ := hu b hb (fun _ => a) continuous_const (fun _ => ha) k
      rw [show f = fun _ => b from funext fun x => e x (Or.inl (mem_univ _))] at kf
      exact kf
    exact ⟨changeTime _ _ left_mem_uIcc right_mem_uIcc,
      changeTime _ _ right_mem_uIcc left_mem_uIcc⟩
  have eq : IsClopen {t | P t} := by
    have h₁ : IsOpen {t | P t} := isOpen_iff_mem_nhds.mpr fun t ht =>
      (step' t).mono fun _ he => he.mp ht
    have h₂ : IsOpen {t | P t}ᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
      (step' t).mono fun _ he => mt he.mpr ht
    exact ⟨isOpen_compl_iff.mp h₂,h₁⟩
  change (1:I) ∈ {t | P t}
  rw [eq.eq_univ ⟨0,start⟩]
  exact mem_univ _

end CircleAtlas
end TwoLink.External
