module

public import TwoLink.External.EngulfTransverseFiber

/-!
# Transverse translations in a Euclidean cell

Only points in a compact part of the cell can occur in the intersection
conditions. Restrict the fixed surface to this compact part before
taking its coordinates. A small translation in these coordinates
preserves the finite smooth parameterization of the pullback.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Engulf

open scoped ContDiff Manifold
open Function Set Metric Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [T2Space X]
    {A : Set (E 5)} {B : Set X} {D : Set (E 5 × E 5)}

lemma Diagram.isCompact (h : Diagram D) : IsCompact D := by
  obtain ⟨ι,_,p,K,h,rfl⟩ := h
  exact isCompact_iUnion fun i => (h i).1.image_of_continuousOn fun z hz =>
    ((h i).2 _ hz).continuousAt.continuousWithinAt

lemma Cell.compact_coordinates (e : Cell X) (hb : Thin B)
    {K : Set (E 5)} (hk : IsCompact K) :
    ∃ C : Set (E 5), Thin C ∧ ∀ z ∈ K, z ∈ C ↔ e.map z ∈ B := by
  have h := hb.inter_closed (hk.image e.continuous).isClosed
  refine ⟨e.inv '' (B ∩ e.map '' K),h.image ?_,?_⟩
  · rintro _ ⟨_,z,_,rfl⟩
    exact (e.inv_diff (mem_range_self _)).1
  intro z hz
  constructor
  · rintro ⟨x,⟨hx,hy⟩,he⟩
    rw [← he,e.right (image_subset_range _ _ hy)]
    exact hx
  · intro hm
    exact ⟨_,⟨hm,z,hz,rfl⟩,e.left z⟩

theorem transverse (e : Cell X) (ha : Thin A) (hb : Thin B) (hd : Diagram D)
    {r : ℝ} (hr : 0 < r) :
    ∃ p : E 5, ‖p‖ < r ∧ Disjoint ((fun x => e.map (p+x)) '' A) B ∧
      Thin (pull e p D B) := by
  let K := (fun z : E 5 × E 5 => z.1 + z.2) ''
    (closedBall 0 r ×ˢ (A ∪ Prod.snd '' D))
  have hk : IsCompact K := ((isCompact_closedBall _ _).prod
    (ha.compact.union (hd.isCompact.image continuous_snd))).image
      (continuous_fst.add continuous_snd)
  obtain ⟨C,hc,he⟩ := e.compact_coordinates hb hk
  obtain ⟨p,hp,hm,ht⟩ := small_translation ha hc hd hr
  have hp' : p ∈ closedBall 0 r := ball_subset_closedBall (mem_ball_zero_iff.mpr hp)
  refine ⟨p,hp,?_,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hy
    exact disjoint_left.mp hm ⟨x,hx,rfl⟩ ((he (p+x) ⟨(p,x),⟨hp',Or.inl hx⟩,rfl⟩).mpr hy)
  have he' (u v : E 5) (h : (u,v) ∈ D) : p+v ∈ C ↔ e.map (p+v) ∈ B :=
    he _ ⟨(p,v),⟨hp',Or.inr ⟨(u,v),h,rfl⟩⟩,rfl⟩
  have h : pull e p D B = e.map '' incidence p D C := by
    ext x
    constructor
    · rintro ⟨u,v,h,hy,rfl⟩
      exact ⟨_,⟨u,v,h,(he' u v h).mpr hy,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,v,h,hy,rfl⟩,rfl⟩
      exact ⟨u,v,h,(he' u v h).mp hy,rfl⟩
  rw [h]
  exact ht.image fun x _ => e.regular.contMDiff x

end TwoLink.External.Engulf
