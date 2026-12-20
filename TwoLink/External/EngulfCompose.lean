module

public import TwoLink.External.EngulfStep
public import TwoLink.External.EngulfTransverse
public import TwoLink.External.EngulfBall

/-!
# Compressing a compact five-manifold between two thin sets

Insert one chart at the beginning of an existing deformation. A generic
recentering avoids the old exceptional locus and gives a thin inverse
relation over it. An open buffer keeps points outside the inserted core
in the compact region already handled by the rest of the deformation.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Metric Function
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]

structure Compression (K : Set X) where
  A : Set X
  B : Set X
  thinA : Thin A
  thinB : Thin B
  f : ℝ → X → X
  motion : ∀ t, t ≠ 0 → ∃ D : X ≃ₘ⟮𝓡 5,𝓡 5⟯ X, (D : X → X) = f t
  smooth : ∀ x, x ∉ B → ContMDiffAt (𝓡 5) (𝓡 5) ∞ (f 0) x
  joint : ∀ x, x ∉ B → ContinuousAt (fun q : ℝ × X => f q.1 q.2) (0,x)
  lands : ∀ x ∈ K, x ∉ B → f 0 x ∈ A

namespace Compression

def empty {K : Set X} (h : K ⊆ ∅) : Compression K where
  A := ∅
  B := ∅
  thinA := Thin.empty
  thinB := Thin.empty
  f _ := id
  motion _ _ := ⟨Diffeomorph.refl _ _ _,rfl⟩
  smooth _ _ := contMDiffAt_id
  joint _ _ := continuousAt_snd
  lands _ hx _ := h hx

variable [T2Space X]

lemma insert {K U : Set X} (e : Cell X) (hK : IsCompact K) (hU : IsOpen U)
    (hs : K \ e.core ⊆ U) (C : Compression (closure U)) :
    Nonempty (Compression K) := by
  obtain ⟨m,hmove⟩ := e.choose_mesh (hK.isClosed.inter e.core_open.isClosed_compl) hU hs
  obtain ⟨p,hp,hdis,hpull⟩ := transverse e m.thin_good C.thinB m.diagram one_pos
  let a := e.center p
  let G := a.map '' m.good
  let H := a.map '' m.bad
  let S := (C.B ∪ H) ∪ pull e p m.relation C.B
  have hG : Thin G := m.thin_good.image (fun x _ => (a.regular x).contMDiffAt)
  have hH : Thin H := m.thin_bad.image (fun x _ => (a.regular x).contMDiffAt)
  have hg : Disjoint G C.B := by
    have he : a.map = fun z => e.map (p+z) := funext (e.center_apply p)
    rwa [show G = a.map '' m.good by rfl,he]
  have h₁ (x : X) (hx : x ∉ S) : x ∉ H := fun h => hx (Or.inl (Or.inr h))
  have h₂ (x : X) (hx : x ∉ S) : a.act m 0 x ∉ C.B :=
    e.act_avoids m p (fun h => hx (Or.inl (Or.inl h))) (h₁ x hx) (fun h => hx (Or.inr h))
  refine ⟨⟨C.A ∪ C.f 0 '' G,S,C.thinA.union
    (hG.image (fun x hx => C.smooth x (disjoint_left.mp hg hx))),
    (C.thinB.union hH).union hpull,fun t => C.f t ∘ a.act m t,?_,?_,?_,?_⟩⟩
  · intro t ht
    obtain ⟨D,hD⟩ := C.motion t ht
    obtain ⟨E,hE⟩ := a.act_motion m ht
    exact ⟨E.trans D,by rw [← hD,← hE]; rfl⟩
  · intro x hx
    exact (C.smooth _ (h₂ x hx)).comp x (a.act_smooth m (h₁ x hx))
  · intro x hx
    exact (C.joint _ (h₂ x hx)).comp
      (f := fun q : ℝ × X => (q.1,a.act m q.1 q.2)) (x := (0,x))
      (continuousAt_fst.prodMk (a.act_joint m (h₁ x hx)))
  · intro x hx hn
    by_cases h : x ∈ e.core
    · exact Or.inr (mem_image_of_mem _ (e.act_core m hp h (h₁ x hn)))
    · exact Or.inl (C.lands _ (subset_closure (hmove p hp ⟨hx,h⟩)) (h₂ x hn))

variable [CompactSpace X]

lemma of_cover {ι : Type} (e : ι → Cell X) (s : Finset ι) {K : Set X} (hK : IsCompact K)
    (hc : K ⊆ ⋃ i ∈ s, (e i).core) : Nonempty (Compression K) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty] at hc
    exact ⟨empty hc⟩
  | @insert i s hi ih =>
    have ho : IsOpen (⋃ j ∈ s, (e j).core) :=
      isOpen_iUnion fun j => isOpen_iUnion fun _ => (e j).core_open
    have hs : K \ (e i).core ⊆ ⋃ j ∈ s, (e j).core := by
      intro x hx
      have hu := hc hx.1
      rw [Finset.set_biUnion_insert] at hu
      exact hu.resolve_left hx.2
    obtain ⟨U,hU,h₁,h₂⟩ := normal_exists_closure_subset
      (hK.isClosed.inter (e i).core_open.isClosed_compl) ho hs
    obtain ⟨C⟩ := ih isClosed_closure.isCompact h₂
    exact insert (e i) hK hU h₁ C

theorem exists_compression [IsManifold (𝓡 5) ∞ X] :
    Nonempty (Compression (univ : Set X)) := by
  choose e he using (fun x : X => exists_cell x)
  have hc : (univ : Set X) ⊆ ⋃ x, (e x).core := fun x _ =>
    mem_iUnion.mpr ⟨x,by have h := (e x).core_mem; rwa [he] at h⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun x => (e x).core_open) hc
  exact of_cover e s isCompact_univ hs

end Compression

def Engulfs (X : Type) [TopologicalSpace X] [ChartedSpace (E 5) X] : Prop :=
  ∀ K : Set X, Thin K → ∃ A : Cell X, K ⊆ range A.map

theorem pairCover [T2Space X] [CompactSpace X] [IsManifold (𝓡 5) ∞ X]
    (h : Engulfs X) : PairCover X := by
  obtain ⟨C⟩ := Compression.exists_compression (X := X)
  obtain ⟨A,hA⟩ := h C.A C.thinA
  obtain ⟨B,hB⟩ := h C.B C.thinB
  let K := (range B.map)ᶜ
  have hc : IsCompact K := B.open_range.isClosed_compl.isCompact
  let U := (fun q : ℝ × X => C.f q.1 q.2) ⁻¹' range A.map
  have hm : ({0} : Set ℝ) ×ˢ K ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    have hn : x ∉ C.B := fun hb => hx (hB hb)
    exact mem_interior_iff_mem_nhds.mpr
      ((C.joint _ hn).preimage_mem_nhds (A.open_range.mem_nhds
        (hA (C.lands x (mem_univ x) hn))))
  obtain ⟨V,W,hV,_,hv,hw,hu⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hm
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hV _ (hv (mem_singleton _))
  have ht : r/2 ∈ V := hr' (by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  obtain ⟨D,hD⟩ := C.motion (r/2) (half_pos hr).ne'
  refine ⟨A.move D.symm,B,?_⟩
  intro x
  by_cases hx : x ∈ range B.map
  · exact Or.inr hx
  have he : C.f (r/2) x ∈ range A.map :=
    show (r/2,x) ∈ U from interior_subset (hu (show (r/2,x) ∈ V ×ˢ W from ⟨ht,hw hx⟩))
  rw [← hD] at he
  obtain ⟨z,hz⟩ := he
  exact Or.inl ⟨z,(congrArg D.symm hz).trans (D.symm_apply_apply x)⟩

end TwoLink.External.Engulf
