module

public import TwoLink.External.MorseBand
public import TwoLink.External.MorsePassageTrans

/-!
# Transporting a marked circle between regular levels

Only the parametrized circle in the ambient space is specified.
The correspondence can be realized with any end collars. This
makes transport composable without choices at the intermediate seam.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped Topology ContDiff Manifold
open Set Function Filter Manifold

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (E 3) X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [ChartedSpace (E 3) Y] [IsManifold (𝓡 3) ∞ Y]
    {f : X → ℝ} {g : Y → ℝ} {a b c : ℝ} {α β γ : Sphere 1 → X}

def Across (f : X → ℝ) (a b : ℝ) (α β : Sphere 1 → X) : Prop :=
  ∀ (A : Level 2 f a) (B : Level 2 f b)
    (L : EndShift 3 f a) (R : EndShift 3 f b),
    ∃ P : Passage A B L R, ∀ u, ∃ v, A.incl v = α u ∧ B.incl (P.e v) = β u

lemma Across.trans (h : Across f a b α β) (k : Across f b c β γ)
    (B : Level 2 f b) (M : EndShift 3 f b) : Across f a c α γ := by
  intro A C L R
  obtain ⟨P,hp⟩ := h A B L M
  obtain ⟨Q,hq⟩ := k B C M R
  refine ⟨P.trans Q,fun u => ?_⟩
  obtain ⟨v,hv,hw⟩ := hp u
  obtain ⟨w,hw',hz⟩ := hq u
  refine ⟨v,hv,?_⟩
  rw [Passage.trans_e,B.injective (hw.trans hw'.symm),hz]

lemma Track.across [T2Space X] [SecondCountableTopology X]
    {S : Type} [TopologicalSpace S] [ChartedSpace (E 2) S] (G : Track 2 f S a b)
    (hab : a < b) (hk : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ x, f x ∈ Icc a b → ¬Critical 3 f x)
    (hm : ∀ u, ∃ s, G.go (s,a) = α u ∧ G.go (s,b) = β u) :
    Across f a b α β := by
  intro A B L R
  obtain ⟨P,hp⟩ := G.passage A B L R hab hk hr
  refine ⟨P,fun u => ?_⟩
  obtain ⟨s,hs,hs'⟩ := hm u
  refine ⟨G.face A (left_mem_Icc.mpr hab.le) s,hs,?_⟩
  rw [hp,G.face_incl,hs']

lemma Passage.across [T2Space X] [SecondCountableTopology X] {A : Level 2 f a} {B : Level 2 f b}
    {L : EndShift 3 f a} {R : EndShift 3 f b} (P : Passage A B L R)
    (hk : IsCompact (f ⁻¹' Icc a b)) (hr : ∀ x, f x ∈ Icc a b → ¬Critical 3 f x)
    (hm : ∀ u, ∃ v, A.incl v = α u ∧ B.incl (P.e v) = β u) :
    Across f a b α β := by
  apply P.track.across P.ab hk hr
  intro u
  obtain ⟨v,hv,hw⟩ := hm u
  exact ⟨v,(P.start_eq v).trans hv,(P.finish_eq v).trans hw⟩

lemma Across.move [T2Space Y] [SecondCountableTopology Y] {U : Set ℝ}
    (h : Across f a b α β) (D : Band 2 f g U)
    (hs : Icc a b ⊆ U) (A : Level 2 f a) (B : Level 2 f b)
    (L : EndShift 3 f a) (R : EndShift 3 f b)
    (hg : Smooth 3 g) (hk : IsCompact (g ⁻¹' Icc a b))
    (hr : ∀ x, f x ∈ Icc a b → ¬Critical 3 f x) :
    Across g a b (D.e ∘ α) (D.e ∘ β) := by
  obtain ⟨P,hp⟩ := h A B L R
  refine (D.track P.track hs).across P.ab hk (D.regular hg hs hr) fun u => ?_
  obtain ⟨v,hv,hw⟩ := hp u
  exact ⟨v,congrArg D.e ((P.start_eq v).trans hv),congrArg D.e ((P.finish_eq v).trans hw)⟩

end TwoLink.External.Morse
