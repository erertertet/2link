module

public import TwoLink.External.CapEndsJoin
import TwoLink.External.SurgeryGroup
import TwoLink.External.SingularCutOpen
import TwoLink.External.SingularLocalRadial
import TwoLink.External.DiagLocal

/-!
# Fundamental group and second homology of a capped end

The intersection of the original space and the open cap is punctured
Euclidean 5-space. It is path connected and has trivial first homology.
We apply van Kampen and Mayer–Vietoris to these two open sets.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.CapEnds.Attachment

open Set Topology Manifold SurgerySpace Singular Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] (A : Attachment X)

private def overlap : Deleted 4 → A.W := A.cap ∘ Subtype.val

private theorem overlap_emb : IsEmbedding A.overlap :=
  A.cap_open.isEmbedding.comp IsEmbedding.subtypeVal

private theorem overlap_eq : range A.overlap = range A.keep ∩ range A.cap := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_,(OpenJoin.glue_symm A.e ((A.target z.val).mpr z.property)).symm⟩,⟨z.val,rfl⟩⟩
  · rintro ⟨⟨x,rfl⟩,z,hz⟩
    have h := (OpenJoin.right_eq_left A.e).mp hz
    exact ⟨⟨z,(A.target z).mp h.1⟩,hz⟩

theorem simple [SimplyConnectedSpace X] : SimplyConnectedSpace A.W := by
  refine simplyConnected_of_two_sets A.keep_open.isOpen_range A.cap_open.isOpen_range
    (simple_range A.keep_open.isEmbedding) (simple_range A.cap_open.isEmbedding)
    ?_ (eq_univ_of_forall (OpenJoin.cover A.e))
  rw [← A.overlap_eq]
  have := deleted_connected (q := 4) (by decide)
  exact isPathConnected_range A.overlap_emb.continuous

theorem h2 [Subsingleton (H₂ X)] : Subsingleton (H₂ A.W) := by
  have := Diag.first_sphere 2
  have : Subsingleton (H 1 (Deleted 4)) :=
    (induced 1 (Local.punctured_equiv (n := 4) 0)).injective.subsingleton
  have := contractible_homology 1 (E 5)
  have P : OpenPair ⟨A.keep,A.keep_open.continuous⟩ ⟨A.cap,A.cap_open.continuous⟩ :=
    ⟨A.keep_open,A.cap_open,OpenJoin.cover A.e⟩
  let e : Deleted 4 ≃ₜ P.cover.W :=
    A.overlap_emb.toHomeomorph.trans (Homeomorph.setCongr A.overlap_eq)
  have vanishes (x : H₂ A.W) : x = 0 := by
    obtain ⟨u,v,he⟩ := P.split (n := 1) e.toHomotopyEquiv x
    rw [he,Subsingleton.elim u 0,Subsingleton.elim v 0,map_zero,map_zero,add_zero]
  exact ⟨fun x y => (vanishes x).trans (vanishes y).symm⟩

end TwoLink.External.CapEnds.Attachment
