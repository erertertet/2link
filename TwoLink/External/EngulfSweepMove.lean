module

public import TwoLink.External.EngulfSweepBridge

/-!
# Moving a single patch in a hypothetical counterexample

The protected set consists of the given compact set and the whole part of
the current plate outside the open patch. Thus any perturbation furnished
by the bridge lemma is injective globally. If the new plate were covered,
the bridge would cover the old one too.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Filter Topology Function Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {p : ℕ} {K : Set X} {B : Set (E p)} {q : E p → E 5} {f : E p → X} {y : E 5}

def Bad (K : Set X) (f : E p → X) : Prop :=
  InjOn f (box p) ∧ Disjoint (f '' interior (box p)) K ∧
    ¬∃ A : Cell X, K ∪ f '' box p ⊆ range A.map

/-- Constraints on a single patch of a plate. -/
structure MovePatch (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] (p : ℕ) where
  B : Set (E p)
  compact : IsCompact B
  inside : B ⊆ interior (box p)
  H : Height p
  supp : tsupport H.h ⊆ interior B
  e : Cell X

namespace MovePatch

variable (P : MovePatch X p)

lemma sub : P.B ⊆ box p := P.inside.trans interior_subset

open Classical in
def move (q : E p → E 5) (f : E p → X) (x : E p) :=
  if P.H.h x = 0 then f x else P.e.map (offset P.H (P.e.inv ∘ f) q x)

lemma move_zero {x : E p} (h : P.H.h x = 0) : P.move q f x = f x :=
  ite_eq_left h

lemma move_out {x : E p} (h : x ∉ tsupport P.H.h) : P.move q f x = f x :=
  P.move_zero (notMem_support.mp (fun he => h (subset_tsupport _ he)))

lemma move_off {x : E p} (h : x ∉ interior P.B) : P.move q f x = f x :=
  P.move_out (fun he => h (P.supp he))

lemma move_in {x : E p} (h : f x ∈ range P.e.map) :
    P.move q f x = P.e.map (offset P.H (P.e.inv ∘ f) q x) := by
  unfold move
  split
  · rename_i hz
    simp only [offset,hz,zero_smul,add_zero,comp_apply,P.e.right h]
  · rfl

def protect (K : Set X) (f : E p → X) := K ∪ f '' (box p \ interior P.B)

lemma protect_thin (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (hf : ∀ x ∈ box p, ContMDiffAt (𝓡 p) (𝓡 5) ∞ f x) :
    Thin (P.protect K f) :=
  hk.union (thin_image hp ((box_compact p).diff isOpen_interior) fun _ hx => hf _ hx.1)

lemma protect_miss (hbad : Bad K f) {x : E p} (h : x ∈ tsupport P.H.h) :
    f x ∉ P.protect K f := by
  have hx := interior_subset (P.supp h)
  rintro (hk|⟨z,hz,he⟩)
  · exact disjoint_left.mp hbad.2.1 (mem_image_of_mem _ (P.inside hx)) hk
  · exact hz.2 ((hbad.1 hz.1 (P.sub hx) he).symm ▸ P.supp h)

lemma not_covered (hbad : Bad K f) (he : ∀ x ∈ P.B, f x ∈ range P.e.map) :
    ¬Covered P.e (P.protect K f) P.B (P.e.inv ∘ f) := by
  rintro ⟨A,ha,hm⟩
  apply hbad.2.2
  refine ⟨A,union_subset (fun _ h => ha (Or.inl h)) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ interior P.B
  · simpa only [comp_apply,P.e.right (he x (interior_subset h))] using hm x (interior_subset h)
  · exact ha (Or.inr ⟨x,⟨hx,h⟩,rfl⟩)

lemma moved_bad (hbad : Bad K f) (he : ∀ x ∈ P.B, f x ∈ range P.e.map)
    (hi : InjOn (offset P.H (P.e.inv ∘ f) q) P.B)
    (hm : ∀ x ∈ P.B, x ∈ tsupport P.H.h →
      P.e.map (offset P.H (P.e.inv ∘ f) q x) ∉ P.protect K f)
    (hn : ¬ Covered P.e (P.protect K f) P.B (offset P.H (P.e.inv ∘ f) q)) :
    Bad K (P.move q f) := by
  have hdis (x) (hx : x ∈ tsupport P.H.h) : P.move q f x ∉ P.protect K f := by
    have h := interior_subset (P.supp hx)
    rw [P.move_in (he x h)]
    exact hm x h hx
  have hinj (x z) (hx : x ∈ P.B) (hz : z ∈ P.B) (h : P.move q f x = P.move q f z) :
      x = z := by
    rw [P.move_in (he x hx),P.move_in (he z hz)] at h
    exact hi hx hz (P.e.inj h)
  have hsep (x z) (hx : x ∈ tsupport P.H.h) (hz : z ∈ box p)
      (h : P.move q f x = P.move q f z) : x = z := by
    by_cases h' : z ∈ interior P.B
    · exact hinj x z (interior_subset (P.supp hx)) (interior_subset h') h
    rw [P.move_off h'] at h
    exact (hdis x hx (Or.inr ⟨z,⟨hz,h'⟩,h.symm⟩)).elim
  refine ⟨?_,disjoint_left.mpr ?_,?_⟩
  · intro x hx z hz h
    by_cases h₁ : x ∈ tsupport P.H.h
    · exact hsep x z h₁ hz h
    by_cases h₂ : z ∈ tsupport P.H.h
    · exact (hsep z x h₂ hx h.symm).symm
    rw [P.move_out h₁,P.move_out h₂] at h
    exact hbad.1 hx hz h
  · rintro _ ⟨x,hx,rfl⟩ hk
    by_cases h : x ∈ tsupport P.H.h
    · exact hdis x h (Or.inl hk)
    rw [P.move_out h] at hk
    exact disjoint_left.mp hbad.2.1 (mem_image_of_mem _ hx) hk
  · rintro ⟨A,ha⟩
    apply hn
    refine ⟨A,?_,fun x hx => ha (Or.inr ⟨x,P.sub hx,P.move_in (he _ hx)⟩)⟩
    rintro _ (h|⟨x,hx,rfl⟩)
    · exact ha (Or.inl h)
    · exact ha (Or.inr ⟨x,hx.1,P.move_off hx.2⟩)

variable [T2Space X]

theorem often_bad (h₀ : AddPoint X) (h₁ : p = 2 → AddPlate 1 X)
    (hp : p = 1 ∨ p = 2) (hk : Thin K)
    (hbad : Bad K f) (he : ∀ x ∈ P.B, f x ∈ range P.e.map)
    (hf : ∀ x ∈ box p, ContMDiffAt (𝓡 p) (𝓡 5) ∞ f x)
    (hu : ∀ x ∈ P.B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (P.e.inv ∘ f) z)
    (hq : ∀ x ∈ P.B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z)
    (hr : Bridge P.B P.H (P.e.inv ∘ f) q y) :
    ∃ᶠ d in 𝓝 (0 : E 5), Bad K (P.move (fun x => q x + d) f) := by
  have hm (x) (hx : x ∈ P.B) (h : x ∈ tsupport P.H.h) :
      P.e.map ((P.e.inv ∘ f) x) ∉ P.protect K f := by
    rw [comp_apply,P.e.right (he _ hx)]
    exact P.protect_miss hbad h
  exact (Bridge.transfer P.e h₀ h₁ hp (P.protect_thin hp hk hf) P.compact hu hq hm hr).mono
    fun _ h => P.moved_bad hbad he h.1 h.2.1 (mt h.2.2 (P.not_covered hbad he))

end MovePatch
end TwoLink.External.Engulf.Sweep
