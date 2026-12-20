module

public import TwoLink.External.SurgeryTransport

/-!
# Choosing a path with prescribed image up to homotopy

Surjectivity on the group at one base point lets us insert a
correcting loop between two arbitrary paths to that point.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Connect

open Function Set Filter FundamentalGroup SurgerySpace
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {b x y : X} {w : Y} {f : C(X,Y)}

theorem realize_path (hs : Surjective (FundamentalGroup.map f b))
    (p : Path x b) (r : Path b y) (q : Path (f x) (f y)) :
    ∃ s : Path x y, Path.Homotopic (s.map f.continuous) q := by
  let P := pathClass (p.map f.continuous)
  let R := pathClass (r.map f.continuous)
  let Q := pathClass q
  obtain ⟨u,hu⟩ := hs (fromPath (P.symm.trans (Q.trans R.symm)))
  rcases u with ⟨⟨s⟩⟩
  have he : pathClass (s.map f.continuous) = P.symm.trans (Q.trans R.symm) :=
    congrArg FundamentalGroup.toPath hu
  refine ⟨p.trans (s.trans r),Path.Homotopic.Quotient.eq.mp ?_⟩
  rw [Path.map_trans,Path.map_trans]
  change P.trans ((pathClass (s.map f.continuous)).trans R) = Q
  rw [he]
  rw [trans_assoc,trans_assoc,symm_trans,trans_refl,← Path.Homotopic.Quotient.trans_assoc,
    trans_symm,refl_trans]

/-- In a marked target a path admits a contraction to the prescribed
point, with the endpoints held fixed during the contraction. -/
def Null (f : C(X,Y)) (p : Path x y) (w : Y) : Prop :=
  ∃ q : Path (f x) (f y), (∀ t, q t = w) ∧ Path.Homotopic (p.map f.continuous) q

theorem realize_null (hs : Surjective (FundamentalGroup.map f b))
    (p : Path x b) (r : Path b y) (hx : f x = w) (hy : f y = w) :
    ∃ s : Path x y, Null f s w := by
  let q := (Path.refl w).cast hx hy
  obtain ⟨s,h⟩ := realize_path hs p r q
  exact ⟨s,q,fun _ => rfl,h⟩

lemma Null.congr {p q : Path x y} (h : Null f p w)
    (he : ∀ t, f (q t) = f (p t)) : Null f q w := by
  obtain ⟨r,hr,hh⟩ := h
  have he' : q.map f.continuous = p.map f.continuous := Path.ext (funext he)
  exact ⟨r,hr,he'.symm ▸ hh⟩

lemma Null.homotopic {p q : Path x y} (h : Null f p w) (he : Path.Homotopic q p) :
    Null f q w := by
  obtain ⟨r,hr,hh⟩ := h
  exact ⟨r,hr,(he.map f).trans hh⟩

end TwoLink.External.Meridian.Connect
