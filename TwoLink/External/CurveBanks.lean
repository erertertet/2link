module

public import TwoLink.External.CurveSlitCollar

/-!
# Pairing sides of disjoint nonseparating circles

For any locally constant label on the complement, each circle sees
exactly the same set of labels as the other. After possibly reversing
one normal coordinate, its negative side faces the positive side of
the other circle and conversely.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

def reflection : Diffeomorph model model (Sphere 1 × ℝ) (Sphere 1 × ℝ) ∞ where
  toFun z := (z.1,-z.2)
  invFun z := (z.1,-z.2)
  left_inv _ := Prod.ext rfl (neg_neg _)
  right_inv _ := Prod.ext rfl (neg_neg _)
  contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
  contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg

variable {X α : Type} [TopologicalSpace X]

def flip (T : Tube X) : Tube X where
  map := T.map ∘ reflection
  emb := T.emb.comp reflection.toHomeomorph.isOpenEmbedding

@[simp] lemma flip_map (T : Tube X) (a : Sphere 1) (t : ℝ) :
    T.flip.map (a,t) = T.map (a,-t) := rfl

@[simp] lemma flip_core (T : Tube X) (a : Sphere 1) : T.flip.core a = T.core a := by
  rw [core,flip_map,neg_zero]
  rfl

@[simp] lemma flip_trace (T : Tube X) : T.flip.trace = T.trace := by
  rw [trace,show T.flip.core = T.core from funext (flip_core T)]
  rfl

lemma Smooth.flip [ChartedSpace (E 2) X] {T : Tube X} (h : T.Smooth) : T.flip.Smooth :=
  fun z => (reflection.isLocalDiffeomorph z).comp _ _ (h _)

lemma flip_scalar (T : Tube X) {x} (hx : x ∈ range T.map) : T.flip.scalar x = -T.scalar x := by
  obtain ⟨⟨a,t⟩,rfl⟩ := hx
  rw [T.scalar_map]
  have he : T.flip.map (a,-t) = T.map (a,t) := by rw [flip_map,neg_neg]
  rw [← he,T.flip.scalar_map]

lemma flip_germ (T : Tube X) {x} (hx : x ∈ T.trace) {f : X → α} {s : Bool} {r : α}
    (h : T.Germ f s x r) : T.flip.Germ f (!s) x r := by
  filter_upwards [h,T.emb.isOpen_range.mem_nhds (T.trace_subset hx)] with z hz hm hs
  rw [flip_scalar T hm] at hs
  apply hz
  cases s
  · exact neg_pos.mp hs
  · exact neg_neg_iff_pos.mp hs

variable [T2Space X] {T U : Tube X} {x y : X} {f : X → α}

lemma side_same (h : Disjoint T.trace U.trace) (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f)
    (s : Bool) (hx : x ∈ U.trace) (hy : y ∈ U.trace) : U.side f s x = U.side f s y :=
  ((U.side_local T.open_compl hf s).mono
    (subset_inter (subset_compl_iff_disjoint_left.mpr h) (Subset.refl U.trace))).constant
        U.trace_connected hx hy

lemma faces (h : Disjoint T.trace U.trace) (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f)
    (ht : IsPreconnected T.traceᶜ) (s : Bool) (hx : x ∈ T.trace) (hy : y ∈ U.trace) :
    T.side f s x = U.side f true y ∨ T.side f s x = U.side f false y := by
  by_contra! hn
  let mark (a : α) := T.side f s x = a
  have h₀ : ∀ z ∈ T.traceᶜ ∩ U.trace, U.side (mark ∘ f) true z = U.side (mark ∘ f) false z := by
    intro z hz
    rw [U.side_comp T.open_compl hf mark _ hz.2 hz.1,U.side_comp T.open_compl hf mark _ hz.2 hz.1,
      side_same h hf true hz.2 hy,side_same h hf false hz.2 hy]
    exact propext (iff_of_false hn.1 hn.2)
  have h' : LocalOn (U.traceᶜ ∩ T.traceᶜ) f := inter_comm T.traceᶜ U.traceᶜ ▸ hf
  obtain ⟨v,⟨hv,hv'⟩,hvs⟩ := T.near hx s ((U.open_compl.eventually_mem
    (disjoint_left.mp h hx)).and (T.germ U.open_compl h' s hx (disjoint_left.mp h hx)))
  obtain ⟨w,⟨hw,hw'⟩,hws⟩ := U.near hy true ((T.open_compl.eventually_mem
    (disjoint_right.mp h hy)).and (U.germ T.open_compl hf true hy (disjoint_right.mp h hy)))
  have hv₁ : v ∈ T.traceᶜ ∩ U.traceᶜ := ⟨fun he => half_ne hvs (T.scalar_core he),hv⟩
  have hw₁ : w ∈ T.traceᶜ ∩ U.traceᶜ := ⟨hw,fun he => half_ne hws (U.scalar_core he)⟩
  have he := U.no_jump T.open_compl ht (hf.comp mark) h₀ hv₁ hw₁
  exact hn.1 ((show mark (f w) from Eq.mp he (hv' hvs).symm).trans (hw' hws))

lemma pair (h : Disjoint T.trace U.trace) (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ)
    (hx : x ∈ T.trace) (hy : y ∈ U.trace) :
    (U.side f true y = T.side f false x ∧ T.side f true x = U.side f false y) ∨
    (U.side f true y = T.side f true x ∧ T.side f false x = U.side f false y) := by
  have h' : LocalOn (U.traceᶜ ∩ T.traceᶜ) f := inter_comm T.traceᶜ U.traceᶜ ▸ hf
  have h₁ := faces h hf ht true hx hy
  have h₂ := faces h hf ht false hx hy
  have h₃ := faces h.symm h' hu true hy hx
  have h₄ := faces h.symm h' hu false hy hx
  grind


/-- Opposite sides face one another for both possible passages. -/
def Paired (T U : Tube X) (f : X → α) : Prop :=
  ∀ x ∈ T.trace, ∀ y ∈ U.trace,
    U.side f true y = T.side f false x ∧ T.side f true x = U.side f false y

theorem paired_or_flip (h : Disjoint T.trace U.trace) (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) :
    T.Paired U f ∨ T.flip.Paired U f := by
  have h' : LocalOn (U.traceᶜ ∩ T.traceᶜ) f := inter_comm T.traceᶜ U.traceᶜ ▸ hf
  let : PathConnectedSpace (Sphere 1) := connected_circle
  let a : Sphere 1 := Classical.arbitrary _
  have hx := T.core_mem a
  have hy := U.core_mem a
  rcases pair h hf ht hu hx hy with he|he
  · left
    intro x hx' y hy'
    rw [side_same h hf true hy' hy,side_same h hf false hy' hy,
      side_same h.symm h' true hx' hx,side_same h.symm h' false hx' hx]
    exact he
  · right
    intro x hx' y hy'
    have ht' : x ∈ T.trace := by rwa [flip_trace] at hx'
    have hflip (s : Bool) : T.flip.side f (!s) x = T.side f s x :=
      T.flip.side_eq hx' (T.flip_germ ht'
        (T.germ U.open_compl h' s ht' (disjoint_left.mp h ht')))
    rw [side_same h hf true hy' hy,side_same h hf false hy' hy,
      show T.flip.side f false x = T.side f true x from hflip true,
      show T.flip.side f true x = T.side f false x from hflip false,
      side_same h.symm h' true ht' hx,side_same h.symm h' false ht' hx]
    exact he

end TwoLink.External.Curve.Tube
