module

public import TwoLink.External.CurveCrossing

/-!
# A complementary region touching opposite sides on distinct arcs

First find a pair of equal side labels. If every such pair is on one
arc of the second circle minus the first, the indicator of this label
has no jump on any arc. It must be constant by nonseparation of the
first circle, which would put all the arcs in a single component.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Filter Topology Function

variable {X α : Type} [TopologicalSpace X]

lemma LocalOn.joined {S : Set X} {f : X → α} (h : LocalOn S f)
    {x y : X} (hx : x ∈ S) (hj : JoinedIn S x y) : f x = f y :=
  (h.mono pathComponentIn_subset).constant
    (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
    (mem_pathComponentIn_self hx) hj

namespace Tube

variable (T U : Tube X)

/-- The components of this open set parameterize the uncut arcs of U. -/
def gaps (U T : Tube X) : Set (Sphere 1) := {a | U.core a ∉ T.trace}

def SeparateArcs (U T : Tube X) : Prop :=
  ∃ a ∈ U.gaps T, ∃ b ∈ U.gaps T, ¬ JoinedIn (U.gaps T) a b

def Matches (f : X → α) (a b : Sphere 1) : Prop :=
  U.side f true (U.core a) = U.side f false (U.core b)

variable [T2Space X] {T U} {f : X → α}

lemma side_joined (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f)
    {a b : Sphere 1} (ha : a ∈ U.gaps T) (hj : JoinedIn (U.gaps T) a b) (s : Bool) :
    U.side f s (U.core a) = U.side f s (U.core b) := by
  have h : U.gaps T ⊆ U.core ⁻¹' (T.traceᶜ ∩ U.trace) := fun u hu => ⟨hu,U.core_mem u⟩
  exact (((U.side_local T.open_compl hf s).pull U.core_continuous).mono h).joined ha hj

lemma matching (hc : T.Crosses U) (he : (T.trace ∩ U.trace).Nonempty)
    (hu : IsPreconnected U.traceᶜ) (hy : (U.gaps T).Nonempty)
    (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f) :
    ∃ a ∈ U.gaps T, ∃ b ∈ U.gaps T, U.Matches f a b := by
  classical
  by_contra! h
  let pos (r : α) := ∃ a ∈ U.gaps T, U.side f true (U.core a) = r
  let mark (r : α) : Bool := decide (pos r)
  obtain ⟨a,ha⟩ := hy
  apply not_regular (f := mark ∘ f) hc he hu ⟨_,ha,U.core_mem a⟩
  refine ⟨hf.comp _,?_⟩
  rintro _ ⟨hb,⟨b,rfl⟩⟩ s
  have eq : mark (U.side f s (U.core b)) = s := by
    cases s
    · apply decide_eq_false
      rintro ⟨a,ha,he⟩
      exact h a ha b hb he
    · exact decide_eq_true ⟨b,hb,rfl⟩
  have hs := U.germ_comp (U.germ T.open_compl hf s (U.core_mem b) hb) mark
  rwa [eq] at hs

lemma side_constant (ht : IsPreconnected T.traceᶜ) (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f)
    (h : ∀ x ∈ T.traceᶜ ∩ U.trace, U.side f true x = U.side f false x)
    {a b : Sphere 1} (ha : a ∈ U.gaps T) (hb : b ∈ U.gaps T) :
    U.side f true (U.core a) = U.side f false (U.core b) := by
  have aux {a : Sphere 1} (ha : a ∈ U.gaps T) (s : Bool) :
      ∃ z ∈ T.traceᶜ ∩ U.traceᶜ, f z = U.side f s (U.core a) := by
    obtain ⟨z,⟨hT,hg⟩,hs⟩ := U.near (U.core_mem a) s
      ((T.open_compl.eventually_mem ha).and (U.germ T.open_compl hf s (U.core_mem a) ha))
    exact ⟨z,⟨hT,fun hm => half_ne hs (U.scalar_core hm)⟩,hg hs⟩
  obtain ⟨z,hz,ez⟩ := aux ha true
  obtain ⟨w,hw,ew⟩ := aux hb false
  exact ez.symm.trans ((U.no_jump T.open_compl ht hf h hz hw).trans ew)

theorem distinct_matching (hc : T.Crosses U) (he : (T.trace ∩ U.trace).Nonempty)
    (ht : IsPreconnected T.traceᶜ) (hu : IsPreconnected U.traceᶜ) (hs : U.SeparateArcs T)
    (hf : LocalOn (T.traceᶜ ∩ U.traceᶜ) f) :
    ∃ a ∈ U.gaps T, ∃ b ∈ U.gaps T, ¬ JoinedIn (U.gaps T) a b ∧ U.Matches f a b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hs
  obtain ⟨a,ha,b,hb,hab⟩ := matching hc he hu ⟨x,hx⟩ hf
  by_contra! h
  have hj {u v} (h₁ : u ∈ U.gaps T) (h₂ : v ∈ U.gaps T) (he : U.Matches f u v) :
      JoinedIn (U.gaps T) u v := by
    by_contra h'
    exact h u h₁ v h₂ h' he
  let mark (r : α) := r = U.side f false (U.core b)
  have hmark : ∀ t ∈ T.traceᶜ ∩ U.trace,
      U.side (mark ∘ f) true t = U.side (mark ∘ f) false t := by
    rintro _ ⟨hu',⟨u,rfl⟩⟩
    rw [U.side_comp T.open_compl hf mark _ (U.core_mem u) hu',
      U.side_comp T.open_compl hf mark _ (U.core_mem u) hu']
    apply propext
    constructor
    · intro he
      exact side_joined hf hu' (hj hu' hb he) false
    · intro he
      have h' : U.Matches f a u := hab.trans he.symm
      exact (side_joined hf ha (hj ha hu' h') true).symm.trans hab
  have hall (u : Sphere 1) (hu' : u ∈ U.gaps T) : JoinedIn (U.gaps T) u b := by
    have he := side_constant ht (hf.comp mark) hmark hu' hb
    rw [U.side_comp T.open_compl hf mark _ (U.core_mem u) hu',
      U.side_comp T.open_compl hf mark _ (U.core_mem b) hb] at he
    exact hj hu' hb (show mark _ from he.symm ▸ (show mark (U.side f false (U.core b)) from rfl))
  exact hxy ((hall x hx).trans (hall y hy).symm)

end Tube
end TwoLink.External.Curve
