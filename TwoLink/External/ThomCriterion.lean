module

public import TwoLink.External.ThomBox
public import TwoLink.External.ThomCharacter

/-!
# A relative degree-two criterion for complements

An open complement is covered near its omitted points by convex
codimension-two charts. Each omitted component meets an incoming
subspace, with a local deformation preserving the complement. If
that subspace has trivial second homology and the incoming complement
injects on the abelianization of the fundamental group, inclusion of
the open complement surjects on second homology.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular CategoryTheory Set Topology

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {O D : Set W}

def Flat (O : Set W) (x : W) : Prop :=
  ∀ U : Set W, IsOpen U → x ∈ U →
    ∃ V : Set W, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace V ∧ IsPathConnected (V ∩ O) ∧
      ∀ z ∈ V, z ∉ O → ∀ R : Set W, IsOpen R → z ∈ R → Shrinks (V ∩ O) R

def Initial (O D : Set W) (x : W) : Prop :=
  ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ ContractibleSpace U ∧ IsPathConnected (U ∩ O) ∧
    IsSimplyConnected (U ∩ D) ∧ Shrinks (U ∩ O) D

theorem Flat.patch {x : W} (h : Flat O x) : Patch O x := by
  obtain ⟨V,ho,hx,_,hc,hp,hs⟩ := h univ isOpen_univ (mem_univ _)
  exact ⟨V,ho,hx,hc,hp,hs⟩

theorem regular_of_flat (hO : IsOpen O) (h : ∀ x, x ∉ O → Flat O x) : Regular O := by
  refine ⟨hO,fun x hx U ho hu => ?_⟩
  obtain ⟨V,ho,hx,hs,hc,hp,_⟩ := h x hx U ho hu
  exact ⟨V,ho,hx,hs,inferInstanceAs (SimplyConnectedSpace V),hp⟩

theorem initial_at {J : ModuleCat.{0} ℤ} [Injective J] {c : Chain 2 W →+ J}
    (hc : Closed c) (hv : Vanish c O) (hr : Relative c O D)
    {x : W} (h : Initial O D x) : At c O x := by
  obtain ⟨U,hu,hx,ht,hp,hs,H⟩ := h
  obtain ⟨q,hq,hz⟩ := hr
  obtain ⟨b,hb⟩ := contractible_primitive hc U
  have := hs.simplyConnectedSpace
  obtain ⟨r,he⟩ := (exact_on_iff _ _).mpr (hb.sub hq).inc.exact_of_simple
  have he' : ExactOn b ((U ∩ O) ∩ D) r := by
    intro e h
    have hu := (h.trans inter_subset_left).trans inter_subset_left
    have ho := (h.trans inter_subset_left).trans inter_subset_right
    have hd := h.trans inter_subset_right
    have k := he e (subset_inter hu hd)
    rwa [Pi.sub_apply,hz _ (subset_inter hd ho),sub_zero] at k
  have hm : Shrinks (U ∩ O) ((U ∩ O) ∩ D) := by
    obtain ⟨f,hf,hg⟩ := H
    exact ⟨f,hf,fun z => ⟨(f z).property,hg z⟩⟩
  obtain ⟨t,ht⟩ := (hb.restrict hv).shrink hp hm he'
  exact ⟨U,hu,hx,hb.relative ht⟩

theorem criterion [PathConnectedSpace X] [PathConnectedSpace Y]
    {x : X} {i : C(Z,W)} {k : C(Y,W)} {u : C(X,Y)}
    (hi : IsEmbedding i) (hk : IsOpenEmbedding k) (hu : IsEmbedding u)
    (hr : range i ∩ range k = range (k.comp u))
    (ha : Function.Injective (Group.Abelianization.map (FundamentalGroup.map u x)))
    (hs : Subsingleton (Ambient.H₂ Z))
    (hf : ∀ z, z ∉ range k → Flat (range k) z)
    (hd : ∀ z, z ∉ range k →
      ∃ (B : Type) (_ : TopologicalSpace B) (_ : PreconnectedSpace B) (f : C(B,W)),
        z ∈ range f ∧ (∀ w, f w ∉ range k) ∧ ∃ w, Initial (range k) (range i) (f w)) :
    Function.Surjective (Ambient.push 2 k) := by
  apply detect hk.isEmbedding
  intro J hJ c hc hv z
  obtain ⟨b,hb,hr'⟩ := align hi hk.isEmbedding hu hr ha hs hc hv
  have hreg := regular_of_flat hk.isOpen_range hf
  rw [← adjust_cycle c b z]
  apply zero_of_local hreg (hc.adjusted b) _ z
  intro w
  by_cases he : w ∈ range k
  · exact at_outside hk.isOpen_range hb he
  obtain ⟨B,t,p,f,⟨v,rfl⟩,ho,⟨a,ha⟩⟩ := hd w he
  exact propagate f hreg (hc.adjusted b) hb ho (fun u => Or.inr (hf _ (ho u)).patch)
    ⟨a,initial_at (hc.adjusted b) hb hr' ha⟩ v

end TwoLink.External.Thom
