module

public import TwoLink.External.CircleSphere
public import TwoLink.External.ComplementProduct
public import TwoLink.External.ComplementWinding

/-!
# The link complement

The smooth embeddings give a normal plane bundle. Orient its local
frames, extend the resulting circle bundle by the radial direction,
and trivialize it on the four-sphere. The product tube obtained this way
supplies the entire complement calculation at any basepoint.
-/

@[expose] public section

namespace TwoLink.External

open TwoLink.Algebra

theorem hasProductTube {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) :
    Nonempty (ProductTube L) :=
  productTube circleTriviality_four m hm L

theorem linkGroup_meridional {m : ℕ} (hm : 2 ≤ m) (L : TwoLink m) (x : L.Complement) :
    Meridional m (L.LinkGroup x) := by
  obtain ⟨T⟩ := hasProductTube hm L
  exact T.meridional hm x

theorem complementFacts : ComplementFacts :=
  complementFacts_of_product (fun _ => hasProductTube)

end TwoLink.External
