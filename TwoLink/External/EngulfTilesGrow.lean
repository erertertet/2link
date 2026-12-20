module

public import TwoLink.External.EngulfTilesParam

/-!
# Engulfing the finite grid one tile at a time

Initially reserve every tile meeting the previously covered compact set.
Then add points, edges, and squares in order of dimension. If the relative
interior of the next tile meets a reserved tile, the whole tile is already
covered. Otherwise all protected points miss its relative interior.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Tile

open Set Filter Topology Function Metric Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {K : Set X} {R : ℝ} {q : Tile} {S : Set Tile} {a : Cell X}

def collect (a : Cell X) (S : Set Tile) : Set X :=
  {y | ∃ q ∈ S, y ∈ a.map '' q.space}

lemma thin_collect (a : Cell X) (h : S ⊆ grid R 2) : Thin (collect a S) := by
  have : Finite S := ((finite_grid R 2).subset h).to_subtype
  have he : collect a S = ⋃ q : S, a.map '' q.val.space := by
    ext x
    rw [mem_iUnion]
    exact ⟨by rintro ⟨q,hq,hx⟩; exact ⟨⟨q,hq⟩,hx⟩,by rintro ⟨⟨q,hq⟩,hx⟩; exact ⟨q,hq,hx⟩⟩
  rw [he]
  exact Thin.iUnion fun q => (thin _ (h q.property).1 (h q.property).2).image
    fun x _ => (a.regular x).contMDiffAt

lemma plate {p : ℕ} (hp : AddPlate p X) (h : q.dim = p) (hK : Thin K)
    (A : Cell X) (hA : K ⊆ range A.map) (a : Cell X)
    (hb : ∀ x ∈ frontier (box p), a.map (param h x) ∈ range A.map)
    (hi : ∀ x ∈ interior (box p), a.map (param h x) ∈ K → a.map '' q.space ⊆ range A.map) :
    ∃ C : Cell X, K ∪ a.map '' q.space ⊆ range C.map := by
  let f := a.map ∘ param h
  by_cases hd : Disjoint (f '' interior (box p)) K
  · have hs (x : E p) : ContMDiffAt (𝓡 p) (𝓡 5) ∞ f x :=
      (a.regular _).contMDiffAt.comp x (param_smooth h).contDiffAt.contMDiffAt
    have hr (x : E p) : Injective (mfderiv (𝓡 p) (𝓡 5) f x) := by
      have ht := (a.regular (param h x)).contMDiffAt.mdifferentiableAt (by simp)
      rw [show f = a.map ∘ param h from rfl,mfderiv_comp x ht
        ((param_smooth h).contDiffAt.contMDiffAt.mdifferentiableAt (by simp))]
      exact ((a.regular _).isDiffImmersionAt (by simp)).mfderiv_injective.comp (regular h x)
    have hm : f '' frontier (box p) ⊆ range A.map := by
      rintro _ ⟨x,hx,rfl⟩
      exact hb _ hx
    have he : f '' box p = a.map '' q.space := by rw [← param_image h,image_image]; rfl
    rw [← he]
    exact hp K hK A hA f hs hr (a.inj.comp (project_param h).injective) hm hd
  obtain ⟨_,⟨x,hx,rfl⟩,hk⟩ := not_disjoint_iff.mp hd
  exact ⟨A,union_subset hA (hi x hx hk)⟩

lemma next_tile (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (h₂ : AddPlate 2 X)
    (hk : Thin K) (hS : S ⊆ grid R 2) (hq : q ∈ grid R 2)
    (hl : ∀ t ∈ grid R 2, t.dim < q.dim → t ∈ S)
    (A : Cell X) (hA : K ∪ collect a S ⊆ range A.map)
    (hr : ¬Disjoint (a.map '' q.space) K → a.map '' q.space ⊆ range A.map) :
    ∃ C : Cell X, (K ∪ collect a S) ∪ a.map '' q.space ⊆ range C.map := by
  have ht := hk.union (thin_collect a hS)
  have hd (p : ℕ) (hp : AddPlate p X) (h : q.dim = p) :
      ∃ C : Cell X, (K ∪ collect a S) ∪ a.map '' q.space ⊆ range C.map := by
    apply plate hp h ht A hA
    · intro x hx
      let y := param h x
      have hy : y ∈ q.space := param_mem h (box_frontier.mp hx).1
      have hdim : (code y).dim < q.dim := (boundary h hx).trans_eq h.symm
      have hv : code y ∈ grid R 2 := ⟨fun z hz => hq.1 z (face_subset hy hz),
        hdim.le.trans hq.2⟩
      exact hA (Or.inr ⟨code y,hl _ hv hdim,mem_image_of_mem _ (code_mem y)⟩)
    · rintro x hx (hy|⟨t,ht,y,hy,he⟩)
      · exact hr (not_disjoint_iff.mpr ⟨_,mem_image_of_mem _ (param_mem h (interior_subset hx)),hy⟩)
      · have hu := overlaps h hx (show param h x ∈ t.space from a.inj he ▸ hy)
        exact fun _ hz => hA (Or.inr ⟨t,ht,image_mono hu hz⟩)
  have hdim := hq.2
  rcases (show q.dim = 0 ∨ q.dim = 1 ∨ q.dim = 2 by omega) with h|h|h
  · rw [singleton h,image_singleton]
    exact h₀ _ ht A hA _
  · exact hd _ h₁ h
  · exact hd _ h₂ h

theorem grow (h₀ : AddPoint X) (h₁ : AddPlate 1 X) (h₂ : AddPlate 2 X)
    (hk : Thin K) (a A : Cell X) (hA : K ⊆ range A.map)
    (hr : ∀ q ∈ grid R 2, ¬Disjoint (a.map '' q.space) K → a.map '' q.space ⊆ range A.map) :
    ∃ C : Cell X, K ∪ collect a (grid R 2) ⊆ range C.map := by
  let P := {q ∈ grid R 2 | ¬Disjoint (a.map '' q.space) K}
  have hp : P ⊆ grid R 2 := fun _ h => h.1
  have hp' : collect a P ⊆ range A.map := by
    rintro y ⟨q,hq,hy⟩
    exact hr q hq.1 hq.2 hy
  let goal := fun S : Set Tile => ∃ C : Cell X, K ∪ collect a (P ∪ S) ⊆ range C.map
  have aux (S : Set Tile) (hs : S ⊆ grid R 2)
      (hl : ∀ q ∈ S, ∀ t ∈ grid R 2, t.dim < q.dim → t ∈ S) : goal S := by
    induction he : S.ncard using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      have hf := (finite_grid R 2).subset hs
      rcases S.eq_empty_or_nonempty with rfl|hn
      · exact ⟨A,union_subset hA (by rw [union_empty]; exact hp')⟩
      obtain ⟨q,hq,hmax⟩ := hf.exists_maximalFor dim S hn
      let D := S \ {q}
      have hD : D ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr ⟨q,hq,fun h => h.2 rfl⟩
      have hm (t : Tile) (ht : t ∈ S) : t.dim ≤ q.dim :=
        le_of_not_gt fun h => h.not_ge (hmax ht h.le)
      have hD' : D ⊆ grid R 2 := hD.1.trans hs
      have hD'' : D.ncard < n := (ncard_lt_ncard hD hf).trans_eq he
      obtain ⟨B,hB⟩ := ih _ hD'' D hD'
        (fun r hr t ht h => ⟨hl r hr.1 t ht h,fun e => by
          have e' : t = q := e
          exact (h.trans_le (hm r hr.1)).ne (congrArg dim e')⟩) rfl
      obtain ⟨C,hC⟩ := next_tile h₀ h₁ h₂ hk (union_subset hp hD') (hs hq)
        (fun t ht h => Or.inr ⟨hl q hq t ht h,fun e => h.ne (congrArg dim e)⟩)
        B hB (fun hu _ hy => hB (Or.inr ⟨q,Or.inl ⟨hs hq,hu⟩,hy⟩))
      refine ⟨C,?_⟩
      rintro y (hy|⟨t,ht,hy⟩)
      · exact hC (Or.inl (Or.inl hy))
      by_cases h : t = q
      · subst t
        exact hC (Or.inr hy)
      exact hC (Or.inl (Or.inr ⟨t,ht.imp_right (fun hu => ⟨hu,h⟩),hy⟩))
  have hh := aux (grid R 2) (Subset.refl _) (fun _ _ _ ht _ => ht)
  unfold goal at hh
  rwa [union_eq_self_of_subset_left hp] at hh

end TwoLink.External.Engulf.Tile
