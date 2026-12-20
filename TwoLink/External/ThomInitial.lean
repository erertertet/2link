module

public import TwoLink.External.ThomCriterion

/-!
# Initial neighborhoods at a collared end

A convex chart with a distinguished time coordinate retracts onto its
time-zero slice. The retraction keeps the two normal coordinates fixed.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom.Box

open Set Topology
open scoped unitInterval

variable {M Y : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace Y] {O D : Set Y}

theorem contractible_slice (B : Box O M) {K : Set (M × E 2)}
    (hk : K ⊆ B.D) (hc : Convex ℝ K) (hn : K.Nonempty)
    (he : ∀ p, B.map p ∈ D ↔ p.val ∈ K) : IsSimplyConnected (range B.map ∩ D) := by
  let j : K → B.D := fun x => ⟨x.val,hk x.property⟩
  have hj : IsEmbedding j := (IsEmbedding.subtypeVal.of_comp_iff).mp IsEmbedding.subtypeVal
  have h : range B.map ∩ D = range (B.map ∘ j) := by
    ext x
    constructor
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨⟨p.val,(he p).mp hp⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨mem_range_self _,(he (j p)).mpr p.property⟩
  rw [h]
  have := hc.contractibleSpace hn
  have := (B.embedding.isEmbedding.comp hj).toHomeomorph.symm.contractibleSpace
  exact inferInstanceAs (SimplyConnectedSpace _)

variable (B : Box O (M × ℝ))

theorem initial {x : Y} (hx : x ∈ range B.map)
    (ht : ∀ p : B.D, ((p.val.1.1,(0 : ℝ)),p.val.2) ∈ B.D)
    (he : ∀ p, B.map p ∈ D ↔ p.val.1.2 = 0) : Initial O D x := by
  refine ⟨_,B.embedding.isOpen_range,hx,B.contractible,B.connected,?_,?_⟩
  · let K := {z : (M × ℝ) × E 2 | z ∈ B.D ∧ z.1.2 = 0}
    have hc : Convex ℝ K := by
      rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ s t hs ht hst
      exact ⟨B.convex ha hb hs ht hst,by simp [ha',hb']⟩
    obtain ⟨p,hp⟩ := hx
    have hn : K.Nonempty := ⟨_,ht p,rfl⟩
    exact B.contractible_slice (K := K) (fun _ h => h.1) hc hn (fun p =>
      (he p).trans ⟨fun h => ⟨p.property,h⟩,fun h => h.2⟩)
  · let R (p : B.D) := ((p.val.1.1,(0 : ℝ)),p.val.2)
    have hR : Continuous R := by unfold R; fun_prop
    let H : C(I × B.D,B.D) := ⟨fun z =>
      ⟨(1 - z.1.val) • z.2.val + z.1.val • R z.2,
        B.convex z.2.property (ht z.2) (sub_nonneg.mpr z.1.property.2)
          z.1.property.1 (sub_add_cancel _ _)⟩,by fun_prop⟩
    apply shrink_image B.embedding.isEmbedding H
    · intro p
      exact Subtype.ext (by simp [H])
    · intro p
      exact (he _).mpr (by simp [H,R])
    · intro t p hp
      apply (B.outside (H (t,p))).mpr
      change ((1 - t.val) • p.val + t.val • R p).2 ≠ 0
      simp only [Prod.snd_add,Prod.smul_snd,R,← add_smul,sub_add_cancel,one_smul]
      exact (B.outside p).mp hp

end TwoLink.External.Thom.Box
