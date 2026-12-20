module

public import TwoLink.External.SurgeryMiddle
public import TwoLink.External.SurgeryLift
public import TwoLink.External.SingularFiniteCollar
public import TwoLink.External.Cochran

/-!
# Integral descent by embedded surgery in a marked filling

Over the four-sphere both end groups vanish. Use the integral functionals
on the actual middle homology directly. This leaves just the meridian
relation for a functional and isotropy on the concrete surgery shell.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set TwoLink.Ambient TwoLink.Algebra TwoLink.Ambient.Surgery SurgerySpace

variable {m : ℕ} {L : TwoLink m} {x : L.Complement}

structure StableState (L : TwoLink m) (x : L.Complement) where
  V : Cobordism (Sphere 4)
  F : V.Filling (fromSphere L)
  connected : PathConnectedSpace F.Outside
  framed : FrameTube.FramedOn (interior V.region)
  marked : F.Marked (x := x) (primeProjection (L.LinkGroup x))

namespace StableState

variable (v : StableState L x)

def prime : PrimeState L x :=
  ⟨⟨v.V,v.F,v.connected,v.framed.framable v.F⟩,v.marked⟩

def operate {s : v.F.Embedded} (T : Cobordism.Filling.Tube s) : StableState L x := by
  let _ := v.connected
  exact ⟨Middle.result T,Middle.disks T,Middle.connected T,
    Middle.framed T v.framed,Middle.marked T v.marked⟩

def stage : Stage (H₂ (Sphere 4)) where
  A := H₂ v.V.Space
  finite := by
    convert Singular.finite_cobordism v.V 2 using 1
    exact Subsingleton.elim _ _
  K := H₂ v.V.Space →+ ℤ
  f := push 2 v.V.mark
  left := push 2 v.V.incoming.endMap
  right := push 2 v.V.outgoing.endMap
  old := push_split 2 _ _ v.V.left
  new := push_split 2 _ _ v.V.right
  form := 0
  meet := AddMonoidHom.id _
  annihilator a b _ := by
    have : Subsingleton (H₂ (Sphere 4)) := sphere_h₂_zero (by decide)
    refine ⟨1,one_ne_zero,?_⟩
    rw [Subsingleton.elim a 0,Subsingleton.elim b 0]
    simp
  dual l _ _ := ⟨l,rfl⟩

def move (w : StableState L x) : Prop :=
  ∃ (s : v.F.Embedded) (T : Cobordism.Filling.Tube s), w = v.operate T

theorem correct (hm : 2 ≤ m)
    (iso : ∀ (u : StableState L x) (s : u.F.Embedded) (T : Cobordism.Filling.Tube s),
      Singular.Cut.Isotropic (Middle.shell T) (pole 2) (pole 2) Singular.orientation₂)
    (mer : ∀ (u : StableState L x) (s : u.F.Embedded) (T : Cobordism.Filling.Tube s)
      (g : H₂ u.V.Space →+ ℤ), g (s.cls Singular.orientation₂) •
        push 2 (Singular.Cut.meridian (Middle.shell T) (pole 2)) (Singular.orientation₂ 1) = 0) :
    ∃ w : StableState L x, Relation.ReflTransGen move v w ∧ Subsingleton (H₂ w.V.Space) := by
  have : Subsingleton (H₂ (Sphere 4)) := sphere_h₂_zero (by decide)
  have op : SingleSurgery (stage (x := x)) move := by
    intro u z _ _
    obtain ⟨s,⟨T⟩,he⟩ := prime_surgery_representative hm u.prime z
    subst z
    exact ⟨u.operate T,⟨s,T,rfl⟩,_,_,Middle.cut T Singular.orientation₂ (pole 2) (pole 2)
      (iso u s T),mer u s T⟩
  obtain ⟨w,hw,hl,_,_⟩ := finish stage move op v
  exact ⟨w,hw,hl.2.subsingleton⟩

end StableState

end TwoLink.External
