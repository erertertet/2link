module

public import TwoLink.External.EngulfCell
public import TwoLink.External.EngulfRadial

/-!
# Two Euclidean cells suffice for the punctured chart

Choose a cell containing the pole. The part missed by the other cell is
compact, hence bounded in coordinates of the first. A radial stretch
centered at the pole moves the entire punctured manifold into the other cell.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Topology Metric Function Filter Manifold Ambient CapEnds Uncap
open scoped ContDiff Manifold

variable {V : Cobordism (Sphere 4)} {C : Capped V}

lemma patch_at_center (A B : Cell C.W) (hc : ∀ x, x ∈ range A.map ∨ x ∈ range B.map) :
    Nonempty (Patch C (A.map 0)) := by
  let := C.hausdorff
  let := C.compact
  have hq : (range B.map)ᶜ ⊆ range A.map := fun x hx => (hc x).resolve_right hx
  obtain ⟨D,hD⟩ := B.open_range.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (A.inv_continuous.mono hq)
  let R := max D 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨S⟩ := exists_stretch hR
  let f := A.extend S.blow
  have hs : ∀ x, x ≠ A.map 0 → f x ∈ range B.map := by
    intro x hx
    by_contra h
    obtain ⟨p,rfl⟩ := (A.extend_mem _ _).mp (hq h)
    have hp : p ≠ 0 := fun e => hx (congrArg A.map e)
    have hu := hD _ h
    rw [show f = A.extend S.blow from rfl,A.extend_map,A.left] at hu
    exact (S.radius hR hp).not_ge (hu.trans (le_max_left _ _))
  have hi : InjOn f {A.map 0}ᶜ := by
    apply A.extend_inj
    apply (S.blow_inj hR).mono
    intro x hx e
    exact hx (congrArg A.map (show x = 0 from e))
  refine ⟨⟨B.inv ∘ f,?_,?_,?_⟩⟩
  · intro x hx
    exact (B.inv_diff (hs x hx)).1.comp x (A.extend_smooth S.blow_fixed (fun p hp =>
      S.blow_smooth (fun e => hx (hp.symm.trans (congrArg A.map e)))))
  · intro x hx
    exact (B.inv_diff (hs x hx)).2.comp (A.extend_regular S.blow_fixed (fun p hp =>
      S.blow_regular hR (fun e => hx (hp.symm.trans (congrArg A.map e)))))
  · intro x hx y hy e
    exact hi hx hy (B.injOn_inv (hs x hx) (hs y hy) e)

theorem patch_of_cover (hc : PairCover C.W) (p : C.W) : Nonempty (Patch C p) := by
  have step : ∀ A B : Cell C.W, (∀ x, x ∈ range A.map ∨ x ∈ range B.map) →
      p ∈ range A.map → Nonempty (Patch C p) := by
    intro A B h hp
    obtain ⟨q,rfl⟩ := hp
    rw [← A.center_zero q]
    apply patch_at_center _ B
    intro x
    rw [A.center_range]
    exact h x
  obtain ⟨A,B,h⟩ := hc
  exact (h p).elim (step A B h) (step B A (fun x => (h x).symm))

end TwoLink.External.Engulf
