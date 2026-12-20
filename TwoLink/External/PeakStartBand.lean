module

public import TwoLink.External.MorsePeakExistence

/-!
# A consecutive one-two pair with room between enlarged stages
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

lemma Label.buffered_pair (hi : H.Label ι) (ha : Sort.Adjacent H.events H.f x y)
    (h₁ : ι x = 1) (h₂ : ι y = 2) :
    ∃ (A : Stage H.f 1 2) (D : Stage H.f 2 1), A.x = x ∧ D.x = y ∧ A.Consecutive D ∧
      H.f A.x+2*A.d < H.f D.x-2*D.d := by
  obtain ⟨p,hp,hl,hu,he⟩ := buffer ha
  have hx := ha.1
  have hy := ha.2.1
  have hab := ha.2.2.1
  obtain ⟨N,hN⟩ := hi _ hx
  obtain ⟨M,hM⟩ := hi _ hy
  let r := (H.f y-H.f x)/5
  have hr : 0 < r := by unfold r;linarith
  obtain ⟨A,hA,h₃,h₄,_⟩ := place N hx (hN.trans h₁) (show 3-N.index = 2 by omega)
    (sub_lt_self _ hp) (lt_add_of_pos_right _ hr)
  obtain ⟨D,hD,h₅,h₆,_⟩ := place M hy (hM.trans h₂) (show 3-M.index = 1 by omega)
    (sub_lt_self _ hr) (lt_add_of_pos_right _ hp)
  rw [hA] at h₄
  rw [hD] at h₅
  have hg : H.f A.x+2*A.d < H.f D.x-2*D.d := by
    rw [hA,hD]
    unfold r at *
    linarith
  refine ⟨A,D,hA,hD,⟨?_,?_,hl.trans h₃,h₆.trans hu,?_,H.compact_band _ (h₆.trans hu).le,?_⟩,hg⟩
  · rw [hA]; exact hx.2
  · rw [hD]; exact hy.2
  · linarith [A.positive,D.positive]
  intro z hz hc
  rw [hA,hD]
  exact isolated_band hu he z ⟨h₃.le.trans hz.1,hz.2.trans h₆.le⟩ hc

theorem Reduced.buffered_stages (hr : H.Reduced ι) (hs : H.Sorted ι) (hn : H.events.Nontrivial)
    (C : B.Collar) :
    ∃ (A : Stage H.f 1 2) (D : Stage H.f 2 1), A.Consecutive D ∧ ι A.x = 1 ∧ ι D.x = 2 ∧
      H.f A.x+2*A.d < H.f D.x-2*D.d := by
  obtain ⟨x,y,ha,h₁,h₂⟩ := hr.adjacent hs hn C
  obtain ⟨A,D,hA,hD,h,hg⟩ := hr.indices.buffered_pair ha h₁ h₂
  exact ⟨A,D,h,(congrArg _ hA).trans h₁,(congrArg _ hD).trans h₂,hg⟩

end TwoLink.External.FibreBody.Height
