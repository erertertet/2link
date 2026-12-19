module

public import TwoLink.ParafreeProof.Marking
public import TwoLink.ParafreeProof.Slice
public import TwoLink.Ambient.Targets

/-!
# The normal p-power covers and integral H₂ of parafree groups

The result applies to the abstract lower-central definition of
parafreeness. The rank-zero and rank-one cases are included.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {P : Type} [Group P] {m : ℕ}

theorem Parafree.small (h : Parafree m P) (hm : m ≤ 1) :
    Nonempty (FreeGroup (Fin m) ≃* P) := by
  have : Subsingleton (Fin m) := ⟨fun i j => Fin.ext (by omega)⟩
  have hp : commutator P ≤ residual P := by
    apply le_iInf
    intro n
    obtain ⟨e⟩ := h.2 n
    let f := e.toMonoidHom.comp (QuotientGroup.mk' (series (FreeGroup (Fin m)) n))
    have : IsCyclic (NilQuot P n) := isCyclic_of_surjective f (e.surjective.comp
      (QuotientGroup.mk'_surjective _))
    simpa only [QuotientGroup.ker_mk'] using
      Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (series P n))
  have he (G : Type) [Group G] (hg : commutator G ≤ ⊥) :
      Function.Bijective (Group.Abelianization.of : G →* _) := by
    refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_,Group.Abelianization.surjective_of _⟩
    rw [Group.Abelianization.ker_of,le_bot_iff.mp hg]
  have hf : commutator (FreeGroup (Fin m)) ≤ ⊥ := by
    have := Group.Abelianization.commutator_le_ker (MonoidHom.id (FreeGroup (Fin m)))
    rwa [MonoidHom.ker_id] at this
  obtain ⟨e⟩ := h.abelianization
  rw [h.1] at hp
  exact ⟨((MulEquiv.ofBijective _ (he _ hf)).trans e).trans (MulEquiv.ofBijective _ (he _ hp)).symm⟩

theorem fiber_of_cyclic_iso (e : P ≃* Multiplicative ℤ) : FreeByCyclic P := by
  have hker : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr e.injective
  have : Subsingleton e.toMonoidHom.ker := by rw [hker]; infer_instance
  let _ := uniqueOfSubsingleton (1 : e.toMonoidHom.ker)
  exact ⟨e.toMonoidHom,e.surjective,Empty,⟨MulEquiv.ofUnique⟩⟩

/-- The stronger normal, prescribed-prime form of virtual fibering. -/
def PrimeFibering : Prop :=
  ∀ (m : ℕ) (P : Type) [Group P] [Group.FG P] [Nontrivial P],
    Parafree m P → ∀ p : ℕ, p.Prime →
    ∃ W : Subgroup P, W.Normal ∧ (∃ r : ℕ, W.index = p^r) ∧ FreeByCyclic W

variable (jz : Published.JaikinZapirain) (os : Published.OkunSchreve)

include jz os

theorem Parafree.normal_cover [Group.FG P] (h : Parafree m P)
    (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime] : HasNormalShiftCover P p := by
  have := nontrivial_fin hm
  obtain ⟨x,hx⟩ := h.mark
  exact normal_shift_cover jz os hx (p_compare (h.test hx)) (h.residually_p p)

theorem Parafree.covers [Group.FG P] (h : Parafree m P) (hm : 2 ≤ m) : CoverPair P :=
  ⟨(h.normal_cover jz os hm 2).forget,(h.normal_cover jz os hm 3).forget⟩

theorem prime_fibering : PrimeFibering := by
  intro m G _ _ hG h p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases hm : 2 ≤ m
  · exact (h.normal_cover jz os hm p).fiber
  obtain ⟨e⟩ := h.small (by omega)
  have he : m = 1 := by
    by_contra hn
    have : m = 0 := by omega
    subst m
    have := e.surjective.subsingleton
    exact not_nontrivial_iff_subsingleton.mpr this hG
  subst m
  let b : (⊤ : Subgroup G) ≃* Multiplicative ℤ :=
    (Subgroup.topEquiv.trans e.symm).trans FreeGroup.mulEquivIntOfUnique
  exact ⟨⊤,inferInstance,⟨0,by simp⟩,fiber_of_cyclic_iso b⟩

theorem virtual_fibering : VirtualFibering := by
  intro m G _ _ _ h
  obtain ⟨W,_,⟨r,e⟩,hf⟩ := prime_fibering jz os m G h 2 (by decide)
  exact ⟨W,⟨e ▸ pow_ne_zero _ (by decide)⟩,hf⟩

theorem Parafree.homology [Group.FG P] (h : Parafree m P) :
    Group.IsFinitelyPresented P ∧ H2Zero P ∧
      ∀ (B : Type) [AddCommGroup B] (n : ℕ),
        Subsingleton (groupHomology (Rep.trivial ℤ P B) (n+3)) := by
  by_cases hm : 2 ≤ m
  · exact (h.covers jz os hm).consequences
  obtain ⟨e⟩ := h.small (by omega)
  exact ⟨Group.IsFinitelyPresented.equiv e,free_homology e ℤ 0,fun B _ n => free_homology e B (n+1)⟩

theorem parafree_presentation : ParafreePresentation :=
  fun _ _ _ _ h => (h.homology jz os).1

theorem parafree_input : TwoLink.Ambient.ParafreeInput := by
  intro m P _ _ h
  obtain ⟨fp,h₂,high⟩ := h.homology jz os
  exact ⟨fp,h₂,high (ZMod 2) 0,high ℤ 1⟩

theorem cover_construction : CoverConstruction := by
  intro m hm G _ h
  obtain ⟨μ,_,hμ⟩ := h.generators
  have := h.fg
  exact (parafree_of_homology hμ h.h₂).covers jz os hm

end TwoLink.Algebra
