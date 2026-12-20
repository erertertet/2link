module

public import TwoLink.External.SurgeryFilling
public import TwoLink.External.SurgeryFrame
public import TwoLink.External.SingularCutSwap
public import TwoLink.Ambient.Middle

/-!
# Middle surgery on a sphere in the filling exterior

Use the two open embeddings of the actual punctured cobordism, with
the original map to the old region and the transfer to the new one.
On the common shell the latter interchanges the sphere factors.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Middle

open Set Topology Ambient

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {V : Cobordism (Sphere 4)} {L : Link (Sphere 4) m}
  {F : V.Filling L} {s : F.Embedded} (T : Cobordism.Filling.Tube s)

def site : Site V 2 2 where
  t := neighborhood (n := 5) rfl T.smooth
  smooth := T.smooth
  dim := rfl
  small := by decide
  inside z := interior_subset (T.inside z)

theorem avoids : (site T).Avoids F := T.avoids

abbrev result : Cobordism (Sphere 4) := (site T).body (site T).simple

abbrev disks : (result T).Filling L :=
  (site T).filling (site T).simple F (avoids T)

theorem connected [PathConnectedSpace F.Outside] : PathConnectedSpace (disks T).Outside :=
  ((site T).outside (site T).simple F (avoids T)).connected_of_base le_rfl le_rfl

theorem framed (h : FrameTube.FramedOn (interior V.region)) :
    FrameTube.FramedOn (interior (result T).region) :=
  (site T).t.framed (site T).smooth (site T).inside h

theorem marked {P : Type} [Group P] {x : L.Exterior} {φ : L.GroupAt x →* P}
    [PathConnectedSpace F.Outside] (h : F.Marked φ) : (disks T).Marked φ := by
  obtain ⟨e,he⟩ := (site T).group F (avoids T) x
  obtain ⟨d,hd⟩ := h
  refine ⟨e.trans d,?_⟩
  change (d.toMonoidHom.comp e.toMonoidHom).comp _ = _
  rw [MonoidHom.comp_assoc,he,hd]

abbrev regions : Domain (site T).t V.Space (result T).Space :=
  (site T).regionDomain (site T).simple

def oldTube : C(Patch 2 2,V.Space) :=
  ⟨(regions T).before.map,(regions T).before.emb.continuous⟩

def newTube : C(Patch 2 2,(result T).Space) :=
  ⟨(regions T).after.map,(regions T).after.emb.continuous⟩

theorem old_spec (z : Patch 2 2) : (oldTube T z).val = T.map z :=
  (regions T).before_spec z

theorem core_spec : Singular.Cut.core (oldTube T) = F.inclusion.comp s.map :=
  ContinuousMap.ext fun z => Subtype.ext ((old_spec T (z,0)).trans (T.core z))

theorem include_open (s : F.Embedded) : IsOpenEmbedding s.includeMap :=
  (isCompact_range (F.inclusion.comp s.map).continuous).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal

theorem include_range : range s.includeMap = (range (regions T).before.core)ᶜ := by
  change range (Subtype.val : s.Punctured → V.Space) = (range (Singular.Cut.core (oldTube T)))ᶜ
  rw [core_spec]
  ext z
  exact ⟨fun ⟨x,h⟩ => h ▸ x.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩

def other : C(s.Punctured,(result T).Space) :=
  (regions T).other (include_open s) (include_range T)

theorem old_cover : Singular.Cut.Tube s.includeMap (oldTube T) :=
  ⟨include_open s,(regions T).before.emb,include_range T⟩

theorem new_cover : Singular.Cut.Tube (other T) (newTube T) :=
  ⟨(regions T).next_open (include_open s) (include_range T),(regions T).after.emb,
    (regions T).next_range (include_range T)⟩

def shell : C(Sphere 2 × Sphere 2,s.Punctured) := (old_cover T).lift

theorem shell_spec (z : Sphere 2 × Sphere 2) : (shell T z).val.val = T.map (z.1,z.2.val) :=
  (congrArg Subtype.val ((old_cover T).lift_spec z)).trans (old_spec T _)

theorem exchange (z : Sphere 2 × Sphere 2) :
    other T (shell T z) = newTube T (z.2,z.1.val) := by
  apply (regions T).dst_emb.injective
  refine ((regions T).next_spec (include_range T) (shell T z)).trans ?_
  refine Eq.trans ?_ ((regions T).after_spec (z.2,z.1.val)).symm
  change (site T).t.transfer (shell T z).val.val = _
  have hn : z.2.val ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere z.2).trans_ne one_ne_zero)
  rw [shell_spec]
  exact ((site T).t.transfer_map (z := (z.1,z.2.val)) hn).trans
    (congrArg (site T).t.insert (flip_sphere z.1 z.2))

/-- All fields except isotropy follow from the geometry of the open cover. -/
def cut (o : Orientation₂) (a b : Sphere 2)
    (h : Singular.Cut.Isotropic (shell T) a b o) :
    Surgery.Cut (s.cls o) (H₂ s.Punctured) (H₂ (result T).Space) := by
  let d := Singular.Cut.swap (old_cover T) (new_cover T) (old_cover T).lift_spec
    (exchange T) o a b h
  refine ⟨d.p,d.q,d.u,d.v,?_,d.old,d.new,d.oldKernel,d.newKernel,d.isotropic⟩
  rw [d.parallel,core_spec]
  rfl

end TwoLink.External.SurgerySpace.Middle
