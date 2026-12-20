module

public import TwoLink.External.MeridianGroup
public import TwoLink.External.SingularSphere
public import TwoLink.CentralLift
public import TwoLink.External.ThomCharacter

/-!
# Detecting the first homology of an attaching circle

A character nontrivial on a loop gives an integral one-cocycle with
nonzero period on that loop. Since H₁(S¹) is infinite cyclic, the
induced map on H₁ is injective. At a partial stage, the dual character
of any remaining meridian descends since all previously attached
meridians lie in its kernel.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Function Singular SurgerySpace
open Ambient (H)

variable {X : Type} [TopologicalSpace X] {x : X}

def loopCycle (q : Path x x) : Cycles 0 X :=
  ⟨single (Hur.edge q),by
    change d 0 _ = 0
    rw [d_edge,Hur.face_edge_zero,Hur.face_edge_one,sub_self]⟩

section Period
variable [PathConnectedSpace X] (χ : FundamentalGroup X x →* Multiplicative ℤ)

def ev : Cycles 0 X →+ ℤ := (lift (Thom.cochain χ)).comp (Cycles 0 X).subtype

theorem ev_bound (z : Chain 2 X) : ev χ (boundary 0 z) = 0 := by
  have hd : (lift (Thom.cochain χ)).comp (d 1) = 0 := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,← Thom.δ_eq]
    exact Thom.cochain_closed χ σ (subset_univ _)
  exact DFunLike.congr_fun hd z

def period : H 1 X →+ ℤ := desc (ev χ) (ev_bound χ)

theorem period_cycle (q : Path x x) :
    period χ (classOf 0 (loopCycle q)) =
      (χ (FundamentalGroup.fromPath ⟦q⟧)).toAdd := by
  rw [period,desc_classOf]
  change lift (Thom.cochain χ) (single (Hur.edge q)) = _
  rw [lift_single,Thom.cochain_loop]
  rfl

end Period

private theorem circle_inj {g : H 1 (Sphere 1) →+ ℤ} {z : H 1 (Sphere 1)}
    (hz : g z ≠ 0) : Injective g := by
  let e := SphereCharts.first
  have he (u : H 1 (Sphere 1)) : g u = e u * g (e.symm 1) := by
    rw [← smul_eq_mul,← map_zsmul]
    congr 1
    apply e.injective
    rw [map_zsmul,e.apply_symm_apply,zsmul_eq_mul,Int.cast_id,mul_one]
  have hn : g (e.symm 1) ≠ 0 := fun h => hz (by rw [he,h,mul_zero])
  intro u v h
  rw [he u,he v] at h
  exact e.injective (mul_right_cancel₀ hn h)

theorem injective_of_character [PathConnectedSpace X] {f : C(Sphere 1,X)}
    {φ : FundamentalGroup X x →* Multiplicative ℤ} (hn : ¬Kills φ f) :
    Injective (Ambient.push 1 f) := by
  obtain ⟨b,p,g,hg⟩ : ∃ b, ∃ p : Path (f b) x, ∃ g,
      φ (carry p (FundamentalGroup.map f b g)) ≠ 1 := by
    unfold Kills at hn
    push Not at hn
    exact hn
  let χ := φ.comp (carry p).toMonoidHom
  let k := (period χ).comp (Ambient.push 1 f)
  rcases g with ⟨⟨q⟩⟩
  have h : k (classOf 0 (loopCycle q)) ≠ 0 := by
    rw [show k = _ from rfl,AddMonoidHom.comp_apply,push_classOf]
    have he : pushCycles 0 f (loopCycle q) = loopCycle (q.map f.continuous) := by
      apply Subtype.ext
      rw [pushCycles_val]
      change push 1 f (single (Hur.edge q)) = _
      rw [push_single]
      rfl
    rw [he,period_cycle]
    exact fun e => hg (congrArg Multiplicative.ofAdd e)
  exact fun _ _ e => circle_inj h (congrArg (period χ) e)

variable {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
  {m : ℕ} {a : Fin m → C(Sphere 1,B)} {b : B} {ν : Fin m → FundamentalGroup B b}

theorem Stage.Built.attaching_inj {D : Stage a} (hD : D.Built)
    (ha : ∀ i, RepresentsLoop (a i) (ν i)) (basis : Algebra.AbelianBasis ν)
    {i : Fin m} (hi : center a i ∉ D.U) :
    Injective (Ambient.push 1 (D.bottom.comp (a i))) := by
  have := hD.connected
  let v (j : Fin m) := if i = j then Multiplicative.ofAdd (1:ℤ) else 1
  obtain ⟨φ,hφ⟩ := (basis.eval (Multiplicative ℤ)).surjective v
  have he (j) : φ (ν j) = v j := congrFun hφ j
  have hk (j) (hj : center a j ∈ D.U) : Kills φ (a j) := by
    rw [ha j,he]
    have hn : i ≠ j := by rintro rfl; exact hi hj
    simp [v,hn]
  obtain ⟨ψ,hψ⟩ := hD.extend hk
  apply injective_of_character (φ := ψ)
  intro h
  have hz := (ha i _).mp h.pull
  rw [← hψ,he] at hz
  change (if i = i then Multiplicative.ofAdd (1:ℤ) else 1) = 1 at hz
  rw [ite_eq_left rfl] at hz
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd hz)

end TwoLink.External.MeridianAttach
