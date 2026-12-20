module

public import TwoLink.External.HurPrism
public import TwoLink.External.SingularClasses
public import TwoLink.CentralLift

/-!
# From singular chains to the inhomogeneous bar resolution

Assign to each ordered simplex the list of labels of consecutive edges,
in reverse order because of Mathlib's convention for paths. In degree
three this reverses the sign of the boundary formula.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Singular TwoLink.Algebra

variable {Y P : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [Group P] {y : Y}
variable (E : FundamentalGroup Y y ≃* P)

def bar₁ : Chain 1 Y →+ Bar.C₁ P := lift fun e => Finsupp.single (label E e) 1

def bar₂ : Chain 2 Y →+ Bar.C₂ P :=
  lift fun σ => Finsupp.single (label E (face σ 0), label E (face σ 2)) 1

def bar₃ : Chain 3 Y →+ Bar.C₃ P :=
  lift fun σ => - Finsupp.single (label E (face (face σ 0) 0),
    label E (face (face σ 0) 2), label E (face (face σ 3) 2)) 1

theorem bar₂_d (x : Chain 2 Y) : Bar.d₂ P (bar₂ E x) = bar₁ E (d 1 x) := by
  have h : (Bar.d₂ P).toAddMonoidHom.comp (bar₂ E) = (bar₁ E).comp (d 1) := by
    apply chain_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,bar₂,bar₁,
      lift_single,d_triangle,map_add,map_sub,Bar.d₂_single,label_mul]
    abel
  exact DFunLike.congr_fun h x

theorem bar₃_d (x : Chain 3 Y) : Bar.d₃ P (bar₃ E x) = bar₂ E (d 2 x) := by
  have h : (Bar.d₃ P).toAddMonoidHom.comp (bar₃ E) = (bar₂ E).comp (d 2) := by
    apply chain_ext
    intro σ
    have h₀₁ : face (face σ 1) 0 = face (face σ 0) 0 := face_face σ 0 0
    have h₀₂ : face (face σ 2) 0 = face (face σ 0) 1 := face_face σ 0 1
    have h₀₃ : face (face σ 3) 0 = face (face σ 0) 2 := face_face σ 0 2
    have h₁₃ : face (face σ 1) 2 = face (face σ 3) 1 := (face_face σ 1 2).symm
    have h₂₃ : face (face σ 2) 2 = face (face σ 3) 2 := (face_face σ 2 2).symm
    simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,bar₃,bar₂,lift_single,
      d_tetrahedron,map_sub,map_add,map_neg,Bar.d₃_single,h₀₁,h₀₂,h₀₃,h₁₃,h₂₃,label_mul]
    abel
  exact DFunLike.congr_fun h x

abbrev BarCycles (P : Type) [Group P] := groupHomology.cycles₂ (Rep.trivial ℤ P ℤ)

def barCycles : Cycles 1 Y →+ BarCycles P where
  toFun x := ⟨bar₂ E x.val, by
    change Bar.d₂ P (bar₂ E x.val) = 0
    rw [bar₂_d,cycle_d,map_zero]⟩
  map_zero' := Subtype.ext (map_zero (bar₂ E))
  map_add' x z := Subtype.ext (map_add (bar₂ E) x.val z.val)

abbrev GroupH (P : Type) [Group P] := groupHomology (Rep.trivial ℤ P ℤ) 2

def project : Cycles 1 Y →+ GroupH P :=
  (groupHomology.H2π (Rep.trivial ℤ P ℤ)).hom.toAddMonoidHom.comp (barCycles E)

theorem project_zero_iff (x : Cycles 1 Y) : project E x = 0 ↔
    ∃ z, Bar.d₃ P z = bar₂ E x.val :=
  groupHomology.H2π_eq_zero_iff (barCycles E x)

theorem project_boundary (z : Chain 3 Y) : project E (boundary 1 z) = 0 :=
  (project_zero_iff E _).mpr ⟨bar₃ E z,bar₃_d E z⟩

def hopf : Ambient.H₂ Y →+ GroupH P := desc (project E) (project_boundary E)

theorem hopf_class (x : Cycles 1 Y) : hopf E (classOf 1 x) = project E x :=
  desc_classOf _ _ _

def evaluate : Bar.C₂ P →+ Residue y :=
  (Finsupp.linearCombination ℤ (Function.uncurry (barScore E))).toAddMonoidHom

theorem evaluate_boundary (z : Bar.C₃ P) : evaluate E (Bar.d₃ P z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => rw [map_add,map_add,hx,hz,add_zero]
  | single p n =>
    obtain ⟨g,h,k⟩ := p
    rw [Bar.d₃_single]
    simp only [evaluate,LinearMap.toAddMonoidHom_coe,map_sub,map_add,
      Finsupp.linearCombination_single,Function.uncurry]
    rw [← smul_sub,← smul_add,← smul_sub]
    have ht := barScore_cocycle E g h k
    rw [show barScore E h k - barScore E (g*h) k + barScore E g (h*k) - barScore E g h =
      (barScore E h k + barScore E g (h*k)) - (barScore E g h + barScore E (g*h) k) by abel,
      ht,sub_self,smul_zero]

theorem prism_chain (z : Chain 2 Y) :
    residual y z = evaluate E (bar₂ E z) + lift (correction E) (d 1 z) := by
  have h : residual y = (evaluate E).comp (bar₂ E) + (lift (correction E)).comp (d 1) := by
    apply chain_ext
    intro σ
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,bar₂,lift_single,d_triangle,
      map_add,map_sub,evaluate,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single,
      one_smul,Function.uncurry]
    exact prism E σ
  exact DFunLike.congr_fun h z

theorem kernel_cycle (x : Cycles 1 Y) (hx : project E x = 0) : Spherical y x.val := by
  obtain ⟨z,hz⟩ := (project_zero_iff E x).mp hx
  rw [← residual_zero_iff,prism_chain E,cycle_d,map_zero,add_zero,← hz,evaluate_boundary]

end TwoLink.External.Hur
