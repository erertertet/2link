module

public import TwoLink.External.GPDirection

/-!
# Controlled perturbations inside a manifold chart

An open condition on the graph of a continuous map is maintained along
a small straight-line perturbation in a target chart. Compactness gives
one bound for all perturbations supported in a prescribed closed set.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.GP

open scoped ContDiff Topology Manifold unitInterval
open Function Set Filter Metric Manifold

variable {d : ℕ}

variable {Y : Type} [TopologicalSpace Y]

def Respects (Ω : Set (Sphere d × Y)) (f : C(Sphere d,Y)) : Prop := ∀ x, (x,f x) ∈ Ω

abbrev Deforms (Ω : Set (Sphere d × Y)) (f g : C(Sphere d,Y)) : Prop :=
  f.HomotopicWith g (Respects Ω)

lemma endpoint {Ω : Set (Sphere d × Y)} {f g : C(Sphere d,Y)} (h : Deforms Ω f g) : Respects Ω g := by
  obtain ⟨H⟩ := h
  intro x
  have hh : (x,H (1,x)) ∈ Ω := H.prop' 1 x
  rwa [H.apply_one] at hh

/-- An additive change in a single target chart. -/
structure Update (e : OpenPartialHomeomorph Y (E 5)) (f g : C(Sphere d,Y)) (u : Sphere d → E 5) : Prop where
  inside : ∀ x, f x ∈ e.source → g x ∈ e.source ∧ e (g x) = e (f x) + u x
  away : ∀ x, f x ∉ e.source → ⇑g =ᶠ[𝓝 x] ⇑f

variable {Ω : Set (Sphere d × Y)} {e : OpenPartialHomeomorph Y (E 5)} {f g : C(Sphere d,Y)}
  {K : Set (Sphere d)} {u : Sphere d → E 5}

lemma Update.outside (h : Update e f g u) {x : Sphere d} (hx : f x ∉ e.source) :
    g x ∉ e.source := by rw [(h.away x hx).eq_of_nhds]; exact hx

lemma Update.equation (h : Update e f g u) {x : Sphere d} (hx : f x ∈ e.source) :
    e ∘ g =ᶠ[𝓝 x] (e ∘ f) + u := by
  filter_upwards [f.continuous.continuousAt.eventually (e.open_source.mem_nhds hx)] with z hz
  exact (h.inside z hz).2

lemma perturbation_radius (ho : IsOpen Ω) (hf : Respects Ω f)
    (hK : IsClosed K) (hsub : MapsTo f K e.source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ w : E 5, ‖w‖ < δ →
      e (f x) + w ∈ e.target ∧ (x,e.symm (e (f x) + w)) ∈ Ω := by
  let A (p : Sphere d × E 5) := e (f p.1) + p.2
  let W := {p : Sphere d × E 5 | f p.1 ∈ e.source ∧ A p ∈ e.target ∧ (p.1,e.symm (A p)) ∈ Ω}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have h₁ : ContinuousAt (fun q : Sphere d × E 5 => f q.1) p :=
      (f.continuous.comp continuous_fst).continuousAt
    have h₂ : ContinuousAt A p :=
      ((e.continuousAt hp.1).comp (f := fun q : Sphere d × E 5 => f q.1) h₁).add continuous_snd.continuousAt
    have h₃ : ContinuousAt (fun q => (q.1,e.symm (A q))) p :=
      continuous_fst.continuousAt.prodMk_nhds ((e.symm.continuousAt hp.2.1).comp h₂)
    exact inter_mem (h₁.preimage_mem_nhds (e.open_source.mem_nhds hp.1))
      (inter_mem (h₂.preimage_mem_nhds (e.open_target.mem_nhds hp.2.1))
        (h₃.preimage_mem_nhds (ho.mem_nhds hp.2.2)))
  have hk : K ×ˢ {(0 : E 5)} ⊆ W := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    change w = 0 at hw
    subst w
    have h := hsub hx
    exact ⟨h,by simpa [A,e.left_inv h] using And.intro (e.map_source h) (hf x)⟩
  obtain ⟨U,V,_,hv,hU,hV,h⟩ :=
    generalized_tube_lemma hK.isCompact isCompact_singleton hw hk
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hV (mem_singleton 0)))
  refine ⟨δ,hδ,fun x hx w hw => ?_⟩
  exact (h (show (x,w) ∈ U ×ˢ V from
    ⟨hU hx,he (by simpa [mem_ball] using hw)⟩)).2


theorem perturb (ho : IsOpen Ω) (hf : Respects Ω f)
    (hK : IsClosed K) (hsub : MapsTo f K e.source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Sphere d → E 5, Continuous u → (∀ x ∉ K, u x = 0) →
      (∀ x, ‖u x‖ < δ) →
      ∃ g : C(Sphere d,Y), Deforms Ω f g ∧ Update e f g u := by
  classical
  obtain ⟨δ,hδ,h⟩ := perturbation_radius ho hf hK hsub
  refine ⟨δ,hδ,?_⟩
  intro u hu hzero hnorm
  let v (p : I × Sphere d) := e (f p.2) + (p.1 : ℝ) • u p.2
  let H (p : I × Sphere d) := if f p.2 ∈ e.source then e.symm (v p) else f p.2
  have hid (p : I × Sphere d) (hp : p.2 ∉ K) : H p = f p.2 := by
    by_cases hx : f p.2 ∈ e.source
    · simp [H,hx,v,hzero p.2 hp,e.left_inv hx]
    · exact ite_eq_right hx
  have hinside (p : I × Sphere d) (hp : f p.2 ∈ e.source) :
      v p ∈ e.target ∧ (p.2,e.symm (v p)) ∈ Ω := by
    by_cases hk : p.2 ∈ K
    · apply h _ hk
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2)
        (hnorm p.2)
    · simpa [v,hzero p.2 hk,e.left_inv hp] using And.intro (e.map_source hp) (hf p.2)
  have hc : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hx : f p.2 ∈ e.source
    · have hc₁ := (f.continuous.comp (continuous_snd (X := I))).continuousAt (x := p)
      have hc₂ : ContinuousAt v p :=
        ((e.continuousAt hx).comp (f := fun q : I × Sphere d => f q.2) hc₁).add
          ((continuous_subtypeVal.comp continuous_fst).continuousAt.smul
            (hu.comp continuous_snd).continuousAt)
      refine ((e.symm.continuousAt (hinside p hx).1).comp hc₂).congr ?_
      filter_upwards [hc₁.eventually (e.open_source.mem_nhds hx)] with q hq
      exact (ite_eq_left hq).symm
    · have hnk : p.2 ∉ K := fun h => hx (hsub h)
      refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hK.isOpen_compl.mem_nhds hnk)] with q hq
      exact (hid q hq).symm
  let g : C(Sphere d,Y) := ⟨fun x => H (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,⟨{
    toFun := H
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩,⟨?_,?_⟩⟩
  · intro x
    by_cases hx : f x ∈ e.source
    · simp [H,v,hx,e.left_inv hx]
    · exact ite_eq_right hx
  · intro t x
    change (x,H (t,x)) ∈ Ω
    by_cases hx : f x ∈ e.source
    · exact (congrArg (fun y => (x,y) ∈ Ω) (show H (t,x) = e.symm (v (t,x)) from
        ite_eq_left hx)).mpr (hinside (t,x) hx).2
    · exact (congrArg (fun y => (x,y) ∈ Ω) (show H (t,x) = f x from ite_eq_right hx)).mpr (hf x)
  · intro x hx
    change H (1,x) ∈ e.source ∧ e (H (1,x)) = _
    have ht := (hinside (1,x) hx).1
    rw [show H (1,x) = e.symm (v (1,x)) from ite_eq_left hx,e.right_inv ht]
    exact ⟨e.map_target ht,by simp [v]⟩
  · intro x hx
    have hn : x ∉ K := fun h => hx (hsub h)
    filter_upwards [hK.isOpen_compl.mem_nhds hn] with y hy
    exact hid (1,y) hy

end TwoLink.External.GP
