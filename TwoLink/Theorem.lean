module

public import TwoLink.External.PeakDescent
public import TwoLink.External.MorseCancel12
public import TwoLink.External.PunctureBody

/-!
# Smooth sliceness and concordance of two-links in the four-sphere

The link and the bound on its number of components are the only data
for the slicing theorem. Concordance keeps the labels and the two
boundary parametrizations fixed.
-/

@[expose] public section

namespace TwoLink

open External

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  FibreBody.Height.model FibreBody.Height.smooth_model

/-- Every ordered smooth two-link with at least two components bounds
disjoint smooth three-balls in the standard five-ball. -/
theorem every_two_link_is_slice {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) :
    SmoothlySlice L := by
  by_contra hn
  obtain ⟨B,h,hk⟩ := FibreBody.blocked_of_not_slice hm hn
  exact FibreBody.Height.resolve (fun p => p.pair.cancel12) h hk

/-- The two prescribed links are the ends of a smooth concordance. -/
theorem any_two_links_are_concordant {m : ℕ} (hm : 2 ≤ m) (L K : TwoLink m) :
    Concordant L K :=
  concordant_of_slice hm (every_two_link_is_slice hm L) (every_two_link_is_slice hm K)

theorem no_nonconcordant_pair : ¬ Problem := by
  rintro ⟨_,hm,L,K,h⟩
  exact h (any_two_links_are_concordant hm L K)

theorem no_geometrically_nonconcordant_pair : ¬ GeometricProblem :=
  fun h => no_nonconcordant_pair h.toProblem

end TwoLink
