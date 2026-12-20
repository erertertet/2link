module

public import TwoLink.External.SpinCharacter
public import TwoLink.External.HurEdges
public import TwoLink.External.ComplementFinite
public import TwoLink.External.SingularClasses

/-!
# The mod-two period on the space of real frames

We close edges using one basepoint in each path component. The parity
character thus yields a cocycle on the entire frame space, including
both orientations. Its period on a parameterized circle detects smooth
extension to the plane.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Singular FrameTube FundamentalGroup FiniteCover
open Path.Homotopic.Quotient renaming mk → pathClass

section Paths

variable {X : Type} [TopologicalSpace X] {b x y : X}

def root (x : X) := (ZerothHomotopy.mk_surjective (ZerothHomotopy.mk x)).choose

lemma joined_root (x : X) : Joined (root x) x :=
  Quotient.exact (ZerothHomotopy.mk_surjective (ZerothHomotopy.mk x)).choose_spec

private lemma root_eq (p : Path x y) : root x = root y := by
  exact congrArg (fun a : ZerothHomotopy X => (ZerothHomotopy.mk_surjective a).choose)
    (ZerothHomotopy.sound p)

lemma close_one (u : Path b x) (p : Path x x) :
    close u u (pathClass p) = 1 ↔ fromPath (pathClass p) = 1 := by
  have eq : close u u (pathClass p) = 1 ↔
      ((pathClass u).trans (pathClass p)).trans (pathClass u).symm =
        Path.Homotopic.Quotient.refl b :=
    ⟨fun h => congrArg FundamentalGroup.toPath h,fun h => congrArg fromPath h⟩
  rw [eq]
  constructor
  · intro h
    have H := congrArg (fun q => (pathClass u).symm.trans (q.trans (pathClass u))) h
    simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans] at H
    rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at H
    exact congrArg fromPath H
  · intro h
    have he : pathClass p = Path.Homotopic.Quotient.refl x := congrArg FundamentalGroup.toPath h
    rw [he,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]

def loopCycle (p : Path x x) : Cycles 0 X :=
  ⟨Singular.single (Hur.edge p),by
    change d 0 _ = 0
    rw [d_edge,Hur.face_edge_zero,Hur.face_edge_one,sub_self]⟩

def aroundClass : Ambient.H 1 (Sphere 1) := classOf 0 (loopCycle around)

lemma push_around (f : C(Sphere 1,X)) :
    Ambient.push 1 f aroundClass = classOf 0 (loopCycle (traverse f)) := by
  rw [aroundClass,push_classOf]
  apply congrArg (classOf 0)
  apply Subtype.ext
  rw [pushCycles_val]
  change push 1 f (Singular.single (Hur.edge around)) = _
  rw [push_single]
  rfl

end Paths

variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ F]
  {x y z : Frames A F} (hd : 3 ≤ Module.finrank ℝ A)

def weight (p : Path x y) : ZMod 2 :=
  (character hd (root x)
    (close (joined_root x).somePath ((joined_root x).trans ⟨p⟩).somePath (pathClass p))).toAdd

private lemma weight_eq (p : Path x y) (b : Frames A F) (h : Joined b x) (he : b = root x) :
    weight hd p =
      (character hd b (close h.somePath (h.trans ⟨p⟩).somePath (pathClass p))).toAdd := by
  subst b
  rfl

theorem weight_add {p : Path x y} {q : Path y z} {r : Path x z} (h : (p.trans q).Homotopic r) :
    weight hd r = weight hd q + weight hd p := by
  let h' := (joined_root x).trans ⟨p⟩
  rw [weight_eq hd q _ h' (root_eq p),weight,weight,← Path.Homotopic.Quotient.eq.mpr h,
    Path.Homotopic.Quotient.mk_trans,close_trans _ h'.somePath _,map_mul]
  rfl

theorem weight_loop (p : Path x x) : weight hd p = 0 ↔ p.Homotopic (Path.refl x) := by
  change character hd (root x)
    (close (joined_root x).somePath (joined_root x).somePath (pathClass p)) = 1 ↔ _
  rw [character_eq_one,close_one,class_eq_one]


def cochain (e : Simplex 1 (Frames A F)) : ZMod 2 := weight hd (Hur.along e)

theorem cochain_edge (p : Path x y) : cochain hd (Hur.edge p) = weight hd p := by
  have hc {a b : Frames A F} (ha : a = x) (hb : b = y) :
      weight hd (p.cast ha hb) = weight hd p := by
    subst a b
    rfl
  have he : Hur.along (Hur.edge p) = p.cast (Hur.edge_zero p) (Hur.edge_one p) := by
    apply Path.ext
    funext t
    exact Hur.edge_interval p t
  rw [cochain,he]
  apply hc

theorem cochain_triangle (σ : Simplex 2 (Frames A F)) :
    cochain hd (face σ 1) = cochain hd (face σ 0) + cochain hd (face σ 2) := by
  obtain ⟨a,b,c,p,q,r,hp,hq,hr,h⟩ := Hur.read σ
  rw [hr,hq,hp,cochain_edge,cochain_edge,cochain_edge]
  exact weight_add hd h

def ev : Cycles 0 (Frames A F) →+ ZMod 2 := (lift (cochain hd)).comp (Cycles 0 _).subtype

theorem ev_bound (c : Chain 2 (Frames A F)) : ev hd (boundary 0 c) = 0 := by
  have h : (lift (cochain (F := F) hd)).comp (d 1) = 0 := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,d_triangle,map_add,map_sub,lift_single,lift_single,lift_single,
      cochain_triangle,AddMonoidHom.zero_apply]
    abel
  exact DFunLike.congr_fun h c

def period : Ambient.H 1 (Frames A F) →+ ZMod 2 := desc (ev hd) (ev_bound hd)

theorem period_eq (g : C(Sphere 1,Frames A F)) :
    period hd (Ambient.push 1 g aroundClass) = weight hd (traverse g) := by
  rw [push_around,period,desc_classOf]
  change lift (cochain hd) (Singular.single (Hur.edge (traverse g))) = _
  rw [lift_single,cochain_edge]

theorem bounds_iff_period (g : C(Sphere 1,Frames A F)) :
    Bounds g ↔ period hd (Ambient.push 1 g aroundClass) = 0 := by
  rw [period_eq,weight_loop]
  exact traverse_null g

theorem extends_iff_period (g : C(Sphere 1,Frames A F)) (hg : Smooth (fun x => (g x).val)) :
    Extends (fun x => (g x).val) ↔ period hd (Ambient.push 1 g aroundClass) = 0 := by
  rw [bounds_iff hg,bounds_iff_period hd]

end TwoLink.External.Spin
