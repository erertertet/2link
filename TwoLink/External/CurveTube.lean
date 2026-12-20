module

public import TwoLink.External.Sphere
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Sides of a two-sided circle

A tube is an open embedding of the entire cylinder into a space.
Only the germs of the signed normal coordinate near the core matter.
A function locally constant off the core has a unique limiting value
on each side. These values vary locally constantly along the core.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Topology Filter Function

theorem connected_circle : PathConnectedSpace (Sphere 1) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  norm_num

theorem local_circle : LocallyPathConnectedSpace (Sphere 1) := by
  let : Fact (Module.finrank ℝ (E (1+1)) = 1+1) := ⟨finrank_euclideanSpace_fin⟩
  exact ChartedSpace.locallyPathConnectedSpace (E 1) _

attribute [local instance] connected_circle local_circle

variable {X α : Type} [TopologicalSpace X]

def LocalOn (S : Set X) (f : X → α) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → f y = f x

namespace LocalOn

variable {U V : Set X} {f : X → α}

lemma constant (h : LocalOn U f) (hu : IsPreconnected U) {x y} (hx : x ∈ U) (hy : y ∈ U) :
    f x = f y := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  refine hu.constant (f := f) ?_ hx hy
  intro z hz
  apply (continuousWithinAt_const (b := f z)).congr_of_eventuallyEq _ rfl
  exact eventually_nhdsWithin_iff.mpr (h z hz)

lemma mono (h : LocalOn U f) (hv : V ⊆ U) : LocalOn V f :=
  fun x hx => (h x (hv hx)).mono fun _ he hy => he (hv hy)

lemma comp {β : Type} (h : LocalOn U f) (g : α → β) : LocalOn U (g ∘ f) :=
  fun x hx => (h x hx).mono fun _ he hy => congrArg g (he hy)

lemma pull {Y : Type} [TopologicalSpace Y] (h : LocalOn U f) {g : Y → X}
    (hg : Continuous g) : LocalOn (g ⁻¹' U) (f ∘ g) :=
  fun y hy => hg.continuousAt.eventually (h (g y) hy)

end LocalOn

def half (s : Bool) : Set ℝ := if s then Ioi 0 else Iio 0

lemma half_open (s : Bool) : IsOpen (half s) := by
  cases s
  · exact isOpen_Iio
  · exact isOpen_Ioi

lemma half_ne {s : Bool} {t : ℝ} (h : t ∈ half s) : t ≠ 0 := by
  cases s
  · exact (show t < 0 from h).ne
  · exact (show 0 < t from h).ne'

lemma half_connected {l u : ℝ} (s : Bool) : IsPreconnected (Ioo l u ∩ half s) := by
  apply Convex.isPreconnected
  apply (convex_Ioo (𝕜 := ℝ) l u).inter
  cases s
  · exact convex_Iio _
  · exact convex_Ioi _

lemma half_near (s : Bool) {U : Set ℝ} (h : U ∈ 𝓝 (0:ℝ)) : (U ∩ half s).Nonempty := by
  obtain ⟨l,u,⟨hl,hu⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  cases s
  · obtain ⟨t,ht,ht'⟩ := exists_between hl
    exact ⟨t,h ⟨ht,ht'.trans hu⟩,ht'⟩
  · obtain ⟨t,ht,ht'⟩ := exists_between hu
    exact ⟨t,h ⟨hl.trans ht,ht'⟩,ht⟩

structure Tube (X : Type) [TopologicalSpace X] where
  map : Sphere 1 × ℝ → X
  emb : IsOpenEmbedding map

namespace Tube

variable (T : Tube X)

def core (x : Sphere 1) : X := T.map (x,0)

def trace : Set X := range T.core

lemma core_continuous : Continuous T.core :=
  T.emb.continuous.comp (continuous_id.prodMk continuous_const)

lemma core_injective : Injective T.core := fun _ _ h => congrArg Prod.fst (T.emb.injective h)

lemma trace_compact : IsCompact T.trace := isCompact_range T.core_continuous

lemma trace_connected : IsPreconnected T.trace :=
  (isPathConnected_range T.core_continuous).isConnected.isPreconnected

lemma open_compl [T2Space X] : IsOpen T.traceᶜ := T.trace_compact.isClosed.isOpen_compl

lemma core_mem (a : Sphere 1) : T.core a ∈ T.trace := mem_range_self _

lemma trace_subset : T.trace ⊆ range T.map := by
  rintro _ ⟨x,rfl⟩
  exact mem_range_self _

lemma map_trace_iff {z : Sphere 1 × ℝ} : T.map z ∈ T.trace ↔ z.2 = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    exact congrArg Prod.snd (T.emb.injective hx.symm)
  · intro h
    exact ⟨z.1,congrArg T.map (Prod.ext rfl h.symm)⟩

def coord := T.emb.toOpenPartialHomeomorph T.map

lemma coord_target : T.coord.target = range T.map := T.emb.toOpenPartialHomeomorph_target _

lemma coord_left (z : Sphere 1 × ℝ) : T.coord.symm (T.map z) = z :=
  T.emb.toOpenPartialHomeomorph_left_inv T.map

lemma coord_right {x : X} (hx : x ∈ range T.map) : T.map (T.coord.symm x) = x :=
  T.emb.toOpenPartialHomeomorph_right_inv T.map hx

def scalar (x : X) : ℝ := (T.coord.symm x).2

lemma scalar_map (a : Sphere 1) (t : ℝ) : T.scalar (T.map (a,t)) = t :=
  congrArg Prod.snd (T.coord_left _)

lemma scalar_continuous {x : X} (h : x ∈ range T.map) : ContinuousAt T.scalar x :=
  (T.coord.continuousAt_symm (by rwa [coord_target])).snd

lemma scalar_zero {x : X} (hx : x ∈ range T.map) : T.scalar x = 0 ↔ x ∈ T.trace := by
  unfold scalar
  rw [← T.map_trace_iff,T.coord_right hx]

lemma scalar_core {x : X} (hx : x ∈ T.trace) : T.scalar x = 0 :=
  (T.scalar_zero (T.trace_subset hx)).mpr hx

def Germ (f : X → α) (s : Bool) (x : X) (a : α) : Prop :=
  ∀ᶠ z in 𝓝 x, T.scalar z ∈ half s → f z = a

lemma near {x : X} (hx : x ∈ T.trace) (s : Bool) {P : X → Prop}
    (h : ∀ᶠ z in 𝓝 x, P z) : ∃ z, P z ∧ T.scalar z ∈ half s := by
  obtain ⟨a,rfl⟩ := hx
  have hc : Continuous (fun t => T.map (a,t)) := T.emb.continuous.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,hs⟩ := half_near s (U := {t | P (T.map (a,t))}) (hc.continuousAt.eventually h)
  exact ⟨_,ht,(T.scalar_map a t).symm ▸ hs⟩

lemma germ_unique {x : X} (hx : x ∈ T.trace) {f : X → α} {s : Bool} {a b : α}
    (ha : T.Germ f s x a) (hb : T.Germ f s x b) : a = b := by
  obtain ⟨z,⟨hz,hz'⟩,hs⟩ := T.near hx s (ha.and hb)
  exact (hz hs).symm.trans (hz' hs)


open Classical in
def side (f : X → α) (s : Bool) (x : X) : α :=
  if h : ∃ a, T.Germ f s x a then h.choose else f x

lemma side_eq {x : X} (hx : x ∈ T.trace) {f : X → α} {s : Bool} {a : α}
    (ha : T.Germ f s x a) : T.side f s x = a := by
  have h : ∃ b, T.Germ f s x b := ⟨a,ha⟩
  rw [side,dite_eq_left h]
  exact T.germ_unique hx h.choose_spec ha

lemma germ {U : Set X} {f : X → α} (hU : IsOpen U)
    (hf : LocalOn (U ∩ T.traceᶜ) f) (s : Bool) {x : X} (hx : x ∈ T.trace) (hu : x ∈ U) :
    T.Germ f s x (T.side f s x) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp
    ((T.emb.continuous.continuousAt (x := (a,0))).preimage_mem_nhds (hU.mem_nhds hu))
  obtain ⟨l,u,hlu,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  let A := pathComponentIn V a
  have hA : A ∈ 𝓝 a := pathComponentIn_mem_nhds hV
  let R := A ×ˢ (Ioo l u ∩ half s)
  have hr : IsPreconnected (T.map '' R) :=
    ((isPathConnected_pathComponentIn (mem_of_mem_nhds hV)).isConnected.isPreconnected.prod
      (half_connected s)).image _ T.emb.continuous.continuousOn
  have hsub : T.map '' R ⊆ U ∩ T.traceᶜ := by
    rintro _ ⟨⟨b,t⟩,⟨hb,ht,ht'⟩,rfl⟩
    exact ⟨h ⟨pathComponentIn_subset hb,hw ht⟩,fun h' => half_ne ht' (T.map_trace_iff.mp h')⟩
  obtain ⟨t,ht⟩ := half_near s (Ioo_mem_nhds hlu.1 hlu.2)
  have ht' : T.map (a,t) ∈ T.map '' R := ⟨_,⟨mem_of_mem_nhds hA,ht⟩,rfl⟩
  have he : T.Germ f s (T.core a) (f (T.map (a,t))) := by
    filter_upwards [T.emb.isOpenMap.image_mem_nhds
      (prod_mem_nhds hA (Ioo_mem_nhds hlu.1 hlu.2))] with z hz hs
    obtain ⟨⟨b,v⟩,⟨hb,hv⟩,rfl⟩ := hz
    rw [scalar_map] at hs
    exact (hf.mono hsub).constant hr ⟨_,⟨hb,hv,hs⟩,rfl⟩ ht'
  rwa [T.side_eq (T.core_mem a) he]

lemma side_local {U : Set X} {f : X → α} (hU : IsOpen U)
    (hf : LocalOn (U ∩ T.traceᶜ) f) (s : Bool) :
    LocalOn (U ∩ T.trace) (T.side f s) := by
  intro x hx
  exact (T.germ hU hf s hx.2 hx.1).eventually_nhds.mono fun _ hg hy =>
    T.side_eq hy.2 hg

lemma germ_comp {β : Type} {s : Bool} {x : X} {a : α} {f : X → α}
    (h : T.Germ f s x a) (g : α → β) : T.Germ (g ∘ f) s x (g a) :=
  h.mono fun _ he hz => congrArg g (he hz)

lemma side_comp {β : Type} {U : Set X} {f : X → α}
    (hU : IsOpen U) (hf : LocalOn (U ∩ T.traceᶜ) f) (g : α → β)
    (s : Bool) {x : X} (hx : x ∈ T.trace) (hu : x ∈ U) :
    T.side (g ∘ f) s x = g (T.side f s x) :=
  T.side_eq hx (T.germ_comp (T.germ hU hf s hx hu) g)



/-- If no point of the core separates two different labels, the label
extends locally constantly through the core. -/
theorem no_jump [T2Space X] {U : Set X} {f : X → α} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : LocalOn (U ∩ T.traceᶜ) f)
    (he : ∀ x ∈ U ∩ T.trace, T.side f true x = T.side f false x)
    {x y : X} (hx : x ∈ U ∩ T.traceᶜ) (hy : y ∈ U ∩ T.traceᶜ) : f x = f y := by
  classical
  let g (z : X) := if z ∈ T.trace then T.side f true z else f z
  have hg : LocalOn U g := by
    intro a ha
    by_cases h : a ∈ T.trace
    · have hn := T.germ hU hf false h ha
      rw [← he a ⟨ha,h⟩] at hn
      filter_upwards [T.emb.isOpen_range.mem_nhds (T.trace_subset h),
        T.side_local hU hf true a ⟨ha,h⟩,T.germ hU hf true h ha,hn] with b hb hs hp hm hu
      unfold g
      rw [ite_eq_left h]
      split_ifs with h'
      · exact hs ⟨hu,h'⟩
      · rcases lt_or_gt_of_ne ((T.scalar_zero hb).not.mpr h') with h₁|h₁
        · exact hm h₁
        · exact hp h₁
    · filter_upwards [T.open_compl.mem_nhds h,hf a ⟨ha,h⟩] with b hb hf' hu
      unfold g
      rw [ite_eq_right hb,ite_eq_right h,hf' ⟨hu,hb⟩]
  simpa only [g,ite_eq_right (show x ∉ T.trace from hx.2),ite_eq_right (show y ∉ T.trace from hy.2)]
    using hg.constant hc hx.1 hy.1

end Tube
end TwoLink.External.Curve
