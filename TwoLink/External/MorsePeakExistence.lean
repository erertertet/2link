module

public import TwoLink.External.MorsePeakConnected
public import TwoLink.External.MorsePeakSphere

/-!
# A nontrivial reduced height has a one-two peak

The first positive-index handle cannot be a two-handle, since its
attaching circle would be nonseparating on the sphere born at the
minimum. Dually the last handle cannot be a one-handle, using the
prescribed top sphere. The latest one and earliest two are therefore
a consecutive pair.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height} {x y : B.X} {ι : B.X → ℕ}
  {a b c : ℝ} {k l : ℕ}

lemma Sorted.lt (hs : H.Sorted ι) (hx : x ∈ H.events) (hy : y ∈ H.events)
    (hi : ι x < ι y) : H.f x < H.f y := by
  rcases lt_trichotomy (H.f x) (H.f y) with h|h|h
  · exact h
  · exact (hi.ne (congrArg ι (H.distinct hx hy h))).elim
  exact (hi.not_ge (hs _ hy _ hx h)).elim

theorem Reduced.first (hr : H.Reduced ι) (hs : H.Sorted ι) (hn : H.events.Nontrivial) :
    ∃ y ∈ H.events, ι y = 1 := by
  obtain ⟨x,⟨hx,h₀⟩,hu⟩ := hr.bottom
  obtain ⟨z,hz,hne⟩ := hn.exists_ne x
  let S := {w ∈ H.events | ι w ≠ 0}
  have hS : S.Finite := H.finite.subset (fun _ h => h.1)
  have hz' : z ∈ S := ⟨hz,fun h => hne (hu z ⟨hz,h⟩)⟩
  obtain ⟨y,⟨hy,hp⟩,hm⟩ := Set.exists_min_image S H.f hS ⟨z,hz'⟩
  refine ⟨y,hy,?_⟩
  by_contra h
  have h₂ : ι y = 2 := by have := hr.upper y hy;omega
  have hl := hs.lt hx hy (by omega)
  obtain ⟨N,hN⟩ := hr.indices _ hy
  obtain ⟨D,hd,ha,hb,_⟩ := place N hy (hN.trans h₂) (show 3-N.index = 1 by omega)
    hl (event_lt hy)
  have he : H.f D.x-D.d < H.f y := by rw [hd];linarith [D.positive]
  obtain ⟨e⟩ := hr.start D.A (he.le.trans (event_lt hy).le) hx h₀ ha (by
    intro w hw hl'
    by_contra hw'
    exact (hl'.trans he).not_ge (hm w ⟨hw,hw'⟩))
  exact D.attachCurve.separates_sphere e
    (hr.attach hs D (hd.symm ▸ hy) ((congrArg ι hd).trans h₂) hb.le)

theorem Reduced.last (hr : H.Reduced ι) (hs : H.Sorted ι) (hn : H.events.Nontrivial)
    (C : B.Collar) : ∃ y ∈ H.events, ι y = 2 := by
  obtain ⟨x,hx,h₁⟩ := hr.first hs hn
  obtain ⟨y,hy,hm⟩ := Set.exists_max_image _ H.f H.finite hn.nonempty
  have hl : ι x ≤ ι y := by
    rcases (hm _ hx).eq_or_lt with he|he
    · exact (congrArg ι (H.distinct hx hy he)).le
    exact hs _ hx _ hy he
  refine ⟨y,hy,?_⟩
  by_contra h
  have hi : ι y = 1 := by have := hr.upper y hy;omega
  obtain ⟨N,hN⟩ := hr.indices _ hy
  obtain ⟨A,ha,_,hb,_⟩ := place N hy (hN.trans hi) (show 3-N.index = 2 by omega)
    (H.pos y) (event_lt hy)
  obtain ⟨e⟩ := between A.B H.top hb.le le_rfl (by
    intro z hz hl' _
    rw [ha] at hl'
    linarith [hm _ hz,A.positive])
  exact A.beltCurve.separates_sphere ((H.rimDiffeo C).toHomeomorph.trans e.symm)
    (hr.belt hs A (ha.symm ▸ hy) ((congrArg ι ha).trans hi))

theorem Reduced.adjacent (hr : H.Reduced ι) (hs : H.Sorted ι) (hn : H.events.Nontrivial)
    (C : B.Collar) : ∃ x y, Sort.Adjacent H.events H.f x y ∧ ι x = 1 ∧ ι y = 2 := by
  let S := {x ∈ H.events | ι x = 1}
  let T := {x ∈ H.events | ι x = 2}
  have hS : S.Finite := H.finite.subset (fun _ h => h.1)
  have hT : T.Finite := H.finite.subset (fun _ h => h.1)
  obtain ⟨x,⟨hx,h₁⟩,hm⟩ := Set.exists_max_image _ H.f hS (hr.first hs hn)
  obtain ⟨y,⟨hy,h₂⟩,hn'⟩ := Set.exists_min_image _ H.f hT (hr.last hs hn C)
  refine ⟨x,y,⟨hx,hy,hs.lt hx hy (by omega),?_⟩,h₁,h₂⟩
  intro z hz hl hu
  have h₃ := hs _ hx _ hz hl
  have h₄ := hs _ hz _ hy hu
  rcases (show ι z = 1 ∨ ι z = 2 by omega) with he|he
  · exact hl.not_ge (hm z ⟨hz,he⟩)
  exact hu.not_ge (hn' z ⟨hz,he⟩)

theorem Reduced.stages (hr : H.Reduced ι) (hs : H.Sorted ι) (hn : H.events.Nontrivial)
    (C : B.Collar) : ∃ (A : Stage H.f 1 2) (D : Stage H.f 2 1),
      A.Consecutive D ∧ ι A.x = 1 ∧ ι D.x = 2 := by
  obtain ⟨x,y,ha,h₁,h₂⟩ := hr.adjacent hs hn C
  obtain ⟨N,hN⟩ := hr.indices _ ha.1
  obtain ⟨M,hM⟩ := hr.indices _ ha.2.1
  have h : Merge.View H H.f := Or.inl rfl
  obtain ⟨A,D,hA,hD,hc⟩ := h.pair ha N M (hN.trans h₁) (show 3-N.index = 2 by omega)
    (hM.trans h₂) (show 3-M.index = 1 by omega)
  exact ⟨A,D,hc,(congrArg _ hA).trans h₁,(congrArg _ hD).trans h₂⟩

end TwoLink.External.FibreBody.Height
