module

public import TwoLink.External.SurgeryMiddle
public import TwoLink.External.CrossIsotropic
public import TwoLink.External.SingularCapFree
public import TwoLink.External.SurgeryLift
public import TwoLink.External.SingularFiniteCollar
public import TwoLink.External.Cochran

/-!
# Integral descent by embedded surgery in a marked filling

Over the four-sphere both end groups vanish. Use the integral functionals
on the actual middle homology directly. The meridian relation follows
from cap products, and the alternating diagonal class gives isotropy
on the concrete surgery shell.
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

/-- The polar exchange gives precisely the integral cut used by descent. -/
theorem operates {s : v.F.Embedded} (T : Cobordism.Filling.Tube s) :
    v.stage.Operates (v.operate T).stage (s.cls Singular.orientation₂) :=
  ⟨_,_,Middle.cut T Singular.orientation₂ (pole 2) (pole 2)
    (Singular.Collar.isotropic T (Middle.shell T) (Middle.shell_spec T) _ _ _),
    Singular.Cap.free_step T (Middle.shell T) (Middle.shell_spec T) _ _⟩

theorem step (hm : 2 ≤ m) : SingleSurgery (stage (x := x)) move := by
  intro u z _ _
  obtain ⟨s,⟨T⟩,he⟩ := prime_surgery_representative hm u.prime z
  subst z
  exact ⟨u.operate T,⟨s,T,rfl⟩,u.operates T⟩

/-- Starting with any marked filling with the sphere framing property,
a finite sequence of actual surgeries suffices to kill integral H₂. -/
theorem correct (hm : 2 ≤ m) :
    ∃ w : StableState L x, Relation.ReflTransGen move v w ∧ Subsingleton (H₂ w.V.Space) := by
  have : Subsingleton (H₂ (Sphere 4)) := sphere_h₂_zero (by decide)
  obtain ⟨w,hw,hl,_,_⟩ := finish stage move (step hm) v
  exact ⟨w,hw,hl.2.subsingleton⟩

end StableState

theorem slice_of_stable_state (hm : 2 ≤ m) (v : StableState L x)
    (identify : ∀ V : Cobordism (Sphere 4), Subsingleton (H₂ V.Space) → Nonempty V.Product) :
    SmoothlySlice L := by
  obtain ⟨w,_,hw⟩ := v.correct hm
  obtain ⟨D⟩ := identify w.V hw
  exact ⟨Radial.balls (D.balls w.F)⟩

end TwoLink.External
