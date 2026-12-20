module

public import TwoLink.External.SingularCapMV
public import TwoLink.External.SingularCutProduct

/-!
# Computing the base projection of a cap on a sphere product

Start with a difference of two copies of the fiber cycle above points.
It lifts through the connecting map for the circle. A second lift gives
a class over the two-sphere. Naturality at each step reduces the cap
calculation to evaluation of the cocycle on the fiber. This constructs
the required integral class without choosing a product orientation.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cap

open Product SphereCharts
open Ambient (H)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {n : ℕ} {r : ℤ}

def over (Y : Type) [TopologicalSpace Y] (f : C(X,Z)) : C(X × Y,Z × Y) :=
  f.prodMap (.id Y)

def projectCap (u : Cocycle (X × Y)) (n : ℕ) : H (n+2) (X × Y) →+ H n X :=
  (Ambient.push n (fst X Y)).comp (act u n)

theorem project_vertical (u : Cocycle (X × Y)) (x : X) {b : H 2 Y}
    {a : Chain 2 Y} (ha : Represents a b) :
    projectCap u 0 (Ambient.push 2 (vertical x) b) = (u.pull (vertical x)).eval a • pt x := by
  rw [projectCap,AddMonoidHom.comp_apply,act_natural,← Ambient.push_comp]
  exact constant_zero _ x ha

theorem project_natural (u : Cocycle (X × Y)) (f : C(Z,X)) (b : H (n+2) (Z × Y)) :
    projectCap u n (Ambient.push _ (over Y f) b) =
      Ambient.push n f (projectCap (u.pull (over Y f)) n b) := by
  rw [projectCap,projectCap,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,act_natural,
    ← Ambient.push_comp,← Ambient.push_comp]
  rfl

theorem project_lift (u : Cocycle (X × Y)) (C : Cover X)
    [ContractibleSpace C.U] [ContractibleSpace C.V]
    (x : H (n+1) X) (z : H (n+2) (C.W × Y))
    (hl : Ambient.push (n+2) (over Y C.left) z = 0)
    (hr : Ambient.push (n+2) (over Y C.right) z = 0)
    (hz : projectCap (u.pull (over Y (.subtypeVal C.W))) n z = r • C.δ n x) :
    ∃ w, projectCap u (n+1) w = r • x := by
  let D := C.pre (fst X Y)
  let i : C(C.W × Y,D.W) := (piece C.W Y).symm.toContinuousMap
  have he : Ambient.push (n+2) i z ∈ (D.δ (n+2)).range := by
    apply (D.mem_range_δ _).mpr
    constructor
    · rw [← Ambient.push_comp]
      change Ambient.push (n+2) ((piece C.U Y).symm.toContinuousMap.comp (over Y C.left)) z = 0
      rw [Ambient.push_comp,hl,map_zero]
    rw [← Ambient.push_comp]
    change Ambient.push (n+2) ((piece C.V Y).symm.toContinuousMap.comp (over Y C.right)) z = 0
    rw [Ambient.push_comp,hr,map_zero]
  obtain ⟨w,hw⟩ := he
  have := contractible_homology n C.U
  have := contractible_homology n C.V
  refine ⟨w,C.δ_injective ?_⟩
  erw [projectCap,AddMonoidHom.comp_apply,C.δ_natural,act_connect,hw,act_natural,
    Cocycle.pull_comp,← Ambient.push_comp,map_zsmul]
  exact hz

lemma vertical_difference [PathConnectedSpace Z] (f : C(X,Z)) (p q : X) (b : H 2 Y) :
    Ambient.push 2 (over Y f)
      (Ambient.push 2 (vertical p) b - Ambient.push 2 (vertical q) b) = 0 := by
  rw [map_sub,← Ambient.push_comp,← Ambient.push_comp]
  change Ambient.push 2 (vertical (f p)) b - Ambient.push 2 (vertical (f q)) b = 0
  rw [vertical_eq (f p) (f q),sub_self]

lemma circle_delta (C : Cover X) (f : ContinuousMap.HomotopyEquiv C.W (Sphere 0))
    (x : H 1 X) : ∃ (m : ℤ) (p q : C.W), C.δ 0 x = m • (pt p - pt q) := by
  obtain ⟨m,k,e⟩ := HZero.pair_span_of_equiv f (pole 0) (-pole 0) zero_pair (C.δ 0 x)
  have h := ((C.mem_range_δ _).mp (show C.δ 0 x ∈ (C.δ 0).range from ⟨x,rfl⟩)).1
  have hh := congrArg (HZero.mass _) h
  rw [e,map_add,map_zsmul,map_zsmul,push_pt,push_pt,map_add,map_zsmul,map_zsmul,
    HZero.mass_pt,HZero.mass_pt,map_zero] at hh
  simp only [zsmul_eq_mul,Int.cast_id,mul_one] at hh
  rw [show k = -m by omega,neg_zsmul,← sub_eq_add_neg,← zsmul_sub] at e
  exact ⟨m,f.invFun (pole 0),f.invFun (-pole 0),e⟩

theorem project_circle (u : Cocycle (Sphere 1 × Y)) {b : H 2 Y}
    {a : Chain 2 Y} (ha : Represents a b)
    (h : ∀ p, (u.pull (vertical p)).eval a = r) (x : H 1 (Sphere 1)) :
    ∃ w, projectCap u 1 w = r • x := by
  obtain ⟨m,p,q,e⟩ := circle_delta (cover 1) (lower 0) x
  let C := cover 1
  apply project_lift (n:=0) u C x
    (m • (Ambient.push 2 (vertical (Y:=Y) p) b - Ambient.push 2 (vertical q) b))
  · rw [map_zsmul,vertical_difference,zsmul_zero]
  · rw [map_zsmul,vertical_difference,zsmul_zero]
  let v := u.pull (over Y (.subtypeVal C.W))
  have hv (p : C.W) : (v.pull (vertical p)).eval a = r := by
    unfold v
    rw [Cocycle.pull_comp]
    exact h p.val
  rw [map_zsmul,map_sub,project_vertical _ _ ha,project_vertical _ _ ha,hv,hv,e,
    ← zsmul_sub,smul_comm]

lemma piece_above [ContractibleSpace X] [Subsingleton (H n Y)] :
    Subsingleton (H n (X × Y)) := by
  let e := (ContractibleSpace.hequiv_unit X).some
  let f := (e.prodCongr (.refl Y)).trans (Homeomorph.uniqueProd Unit Y).toHomotopyEquiv
  exact (induced n f).injective.subsingleton

theorem project_sphere [Subsingleton (H 3 Y)] (u : Cocycle (Sphere 2 × Y)) {b : H 2 Y}
    {a : Chain 2 Y} (ha : Represents a b)
    (h : ∀ p, (u.pull (vertical p)).eval a = r) (x : H 2 (Sphere 2)) :
    ∃ w, projectCap u 2 w = r • x := by
  let C := cover 2
  let e := lower 1
  let v := u.pull (over Y (.subtypeVal C.W))
  let g := over Y e.invFun
  have hv (p : Sphere 1) : ((v.pull g).pull (vertical p)).eval a = r := by
    unfold v
    rw [Cocycle.pull_comp,Cocycle.pull_comp]
    exact h (e.invFun p).val
  obtain ⟨w,hw⟩ := project_circle (v.pull g) ha hv (Ambient.push 1 e.toFun (C.δ 1 x))
  have := piece_above (X:=C.U) (Y:=Y) (n:=3)
  have := piece_above (X:=C.V) (Y:=Y) (n:=3)
  apply project_lift (n:=1) u C x (Ambient.push 3 g w) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  rw [project_natural,hw,map_zsmul,induced_inverse _ _ _ e.left_inv]

end TwoLink.Singular.Cap
