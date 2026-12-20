module

public import TwoLink.Ambient.Represent
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Degree-two Hurewicz and Hopf inputs for surgery

Use the sphere model of π₂, i.e. based maps modulo based homotopy. Only
its underlying pointed set is needed. Fix one point and one integral
generator on the domain. The low-degree exact sequence and injectivity
of the Hurewicz map for simply connected targets are explicit hypotheses.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hurewicz

open Ambient
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Based homotopy of based spheres, keeping the chosen point fixed. -/
def basedSetoid (b : Sphere 2) (x : X) : Setoid {f : C(Sphere 2,X) // f b = x} where
  r f g := ContinuousMap.HomotopicRel f.val g.val {b}
  iseqv := ⟨fun f => ContinuousMap.HomotopicRel.refl f.val,
    fun h => h.symm,fun h k => h.trans k⟩

abbrev Pi₂ (b : Sphere 2) (x : X) := Quotient (basedSetoid b x)

/-- The degree-two Hurewicz map, defined by the image of the generator. -/
def hur (b : Sphere 2) (o : Orientation₂) (x : X) : Pi₂ b x → H₂ X :=
  Quotient.lift (fun f => push 2 f.val (o 1)) (by
    intro f g e
    obtain ⟨h⟩ := ContinuousMap.HomotopicRel.homotopic e
    rw [push_homotopy 2 h])

def BasedInjectivity (b : Sphere 2) (o : Orientation₂) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X),
    Function.Injective (hur b o x)

/-- The sequence π₂(X,x) → H₂(X) → H₂(π₁(X,x)) → 0. -/
def HopfSequence (b : Sphere 2) (o : Orientation₂) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
    ∃ a : H₂ X →+ groupHomology (Rep.trivial ℤ (FundamentalGroup X x) ℤ) 2,
      Function.Exact (hur b o x) a ∧ Function.Surjective a

variable {b : Sphere 2} {o : Orientation₂}

lemma generator (o : Orientation₂) (z : H₂ (Sphere 2)) :
    o.symm z • o 1 = z := by
  rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one,o.apply_symm_apply]

lemma const_zero (y : Y) (z : H₂ (Sphere 2)) :
    push 2 (ContinuousMap.const (Sphere 2) y) z = 0 := by
  have hp : Subsingleton (H₂ Unit) := ModuleCat.isZero_iff_subsingleton.mp
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) 2 (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by decide))
  let p := ContinuousMap.const (Sphere 2) ()
  let q := ContinuousMap.const Unit y
  change push 2 (q.comp p) z = 0
  rw [push_comp,show push 2 p z = 0 from hp.elim _ _,map_zero]

theorem hurewiczTwo (inj : BasedInjectivity b o) : HurewiczTwo := by
  intro Y _ _ e f hf
  let u : {g : C(Sphere 2,Y) // g b = f b} := ⟨f,rfl⟩
  let v : {g : C(Sphere 2,Y) // g b = f b} := ⟨ContinuousMap.const (Sphere 2) (f b),rfl⟩
  have eq : Quotient.mk (basedSetoid b (f b)) u = Quotient.mk _ v := by
    apply inj Y (f b)
    change push 2 f (o 1) = push 2 (ContinuousMap.const (Sphere 2) (f b)) (o 1)
    rw [const_zero,← generator e (o 1),map_zsmul,hf,zsmul_zero]
  have h : ContinuousMap.HomotopicRel u.val v.val {b} := Quotient.exact eq
  exact ⟨f b,h.homotopic⟩

/-- Transport integral group homology along the chosen marking. -/
def groupIso {G P : Type} [Group G] [Group P] (e : G ≃* P) :
    groupHomology (Rep.trivial ℤ G ℤ) 2 ≃+ groupHomology (Rep.trivial ℤ P ℤ) 2 :=
  (groupHomology.mapIso (A := Rep.trivial ℤ G ℤ) (B := Rep.trivial ℤ P ℤ)
    e (LinearEquiv.refl ℤ ℤ) (fun _ => rfl) 2).toLinearEquiv.toAddEquiv

lemma representative {x : X} {z : H₂ X} (h : z ∈ Set.range (hur b o x)) :
    ∃ f : C(Sphere 2,X), push 2 f (o 1) = z := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨f,rfl⟩ := Quotient.exists_rep u
  exact ⟨f.val,rfl⟩

/-- The generating classes may have opposite signs. Rescale the requested
class before invoking exactness, then undo the rescaling in the domain. -/
theorem hopfKernel (seq : HopfSequence b o) : HopfKernel := by
  intro Y _ _ y P _ e w
  obtain ⟨a,ha,_⟩ := seq Y y
  let E := groupIso e
  refine ⟨E.toAddMonoidHom.comp a,fun z hz => ?_⟩
  have hz' : a z = 0 := E.injective (hz.trans (map_zero E).symm)
  obtain ⟨f,hf⟩ := representative ((ha (w.symm (o 1) • z)).mp (by
    rw [map_zsmul,hz',zsmul_zero]))
  have hi : o.symm (w 1) * w.symm (o 1) = 1 := by
    apply w.injective
    have eq : o.symm (w 1) • w.symm (o 1) = o.symm (w 1) * w.symm (o 1) := by
      rw [zsmul_eq_mul,Int.cast_id]
    rw [← eq,map_zsmul,w.apply_symm_apply,generator]
  refine ⟨f,?_⟩
  rw [← generator o (w 1),map_zsmul,hf,smul_smul,hi,one_smul]

/-! ## Moving the basepoint of a sphere

The sequence is only exact at a fixed basepoint. To apply it to a
composite landing at a different basepoint, pinch a small cap of the
sphere and move its centre along a path. -/

namespace Move

def clamp (u : ℝ) : I := Set.projIcc 0 1 zero_le_one u

lemma clamp_left {u : ℝ} (h : u ≤ 0) : clamp u = 0 := Set.projIcc_of_le_left _ h

lemma clamp_right {u : ℝ} (h : 1 ≤ u) : clamp u = 1 := Set.projIcc_of_right_le _ h

lemma continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

def time (b : Sphere 2) (q : I × Sphere 2) : ℝ :=
  2*(q.1 : ℝ) - 2*‖(b : E 3) - q.2.val‖

lemma continuous_time (b : Sphere 2) : Continuous (time b) := by
  unfold time
  fun_prop

def blend (b : Sphere 2) (q : I × Sphere 2) : E 3 :=
  q.2.val + (clamp (time b q) : ℝ) • ((b : E 3) - q.2.val)

lemma unit_norm (b : Sphere 2) : ‖(b : E 3)‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using b.property

lemma blend_ne (b : Sphere 2) (q : I × Sphere 2) : blend b q ≠ 0 := by
  by_cases ht : time b q ≤ 0
  · rw [blend,clamp_left ht,show ((0 : I) : ℝ) = 0 from rfl,zero_smul,add_zero,← norm_ne_zero_iff,unit_norm]
    exact one_ne_zero
  have hs := (clamp (time b q)).property
  have h : ‖(b : E 3) - q.2.val‖ < 1 := by
    unfold time at ht
    linarith [q.1.property.2]
  intro he
  have eq := congrArg norm (eq_neg_of_add_eq_zero_right (show q.2.val +
    (clamp (time b q) : ℝ) • ((b : E 3) - q.2.val) = 0 from he))
  rw [norm_neg,unit_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at eq
  have hh := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg ((b : E 3) - q.2.val))
  linarith

def pinch (b : Sphere 2) (q : I × Sphere 2) : Sphere 2 :=
  ⟨‖blend b q‖⁻¹ • blend b q,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr
        (blend_ne b q))]⟩

lemma continuous_pinch (b : Sphere 2) : Continuous (pinch b) := by
  have hb : Continuous (blend b) :=
    continuous_snd.subtypeVal.add
      ((continuous_clamp.comp (continuous_time b)).subtypeVal.smul
        (continuous_const.sub continuous_snd.subtypeVal))
  exact ((hb.norm.inv₀ fun q => norm_ne_zero_iff.mpr (blend_ne b q)).smul hb).subtype_mk _

lemma pinch_right (b : Sphere 2) (q : I × Sphere 2) (h : 1 ≤ time b q) :
    pinch b q = b := by
  apply Subtype.ext
  have eq : blend b q = (b : E 3) := by
    rw [blend,clamp_right h,show ((1 : I) : ℝ) = 1 from rfl,one_smul,add_comm,sub_add_cancel]
  change ‖blend b q‖⁻¹ • blend b q = (b : E 3)
  rw [eq,unit_norm,inv_one,one_smul]

lemma pinch_left (b : Sphere 2) (q : I × Sphere 2) (h : time b q ≤ 0) :
    pinch b q = q.2 := by
  apply Subtype.ext
  have eq : blend b q = q.2.val := by
    rw [blend,clamp_left h,show ((0 : I) : ℝ) = 0 from rfl,zero_smul,add_zero]
  change ‖blend b q‖⁻¹ • blend b q = q.2.val
  rw [eq,unit_norm,inv_one,one_smul]

/-- Move the value of any sphere map at b to any chosen point x. -/
theorem move [PathConnectedSpace X] (b : Sphere 2) (f : C(Sphere 2,X)) (x : X) :
    ∃ g : C(Sphere 2,X), g b = x ∧ f.Homotopic g := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f b) x
  let F : I × Sphere 2 → X := fun q =>
    if time b q ≤ 1 then f (pinch b q) else γ (clamp (time b q - 1))
  have hc : Continuous F := by
    refine continuous_if_le (continuous_time b) continuous_const
      (f.continuous.comp (continuous_pinch b)).continuousOn
      (γ.continuous.comp (continuous_clamp.comp
        ((continuous_time b).sub continuous_const))).continuousOn ?_
    intro q he
    change time b q = 1 at he
    rw [pinch_right b q he.ge,he,sub_self,clamp_left le_rfl,γ.source]
  let g : C(Sphere 2,X) := ⟨fun p => F (1,p),hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,?_,⟨⟨⟨F,hc⟩,?_,fun _ => rfl⟩⟩⟩
  · have he : time b (1,b) = 2 := by simp [time]
    change F (1,b) = x
    unfold F
    rw [he,ite_eq_right (by norm_num : ¬ (2 : ℝ) ≤ 1),clamp_right (by norm_num),γ.target]
  · intro p
    have he : time b (0,p) ≤ 0 := by
      change 2*(0 : ℝ) - 2*‖(b : E 3) - p.val‖ ≤ 0
      linarith [norm_nonneg ((b : E 3) - p.val)]
    change F (0,p) = f p
    unfold F
    rw [ite_eq_left (he.trans zero_le_one),pinch_left b _ he]

end Move

/-- In a simply connected source the last group vanishes. -/
theorem spherical (seq : HopfSequence b o) [SimplyConnectedSpace Y] (z : H₂ Y) :
    ∃ f : C(Sphere 2,Y), push 2 f (o 1) = z := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨a,ha,_⟩ := seq Y y
  have h : Subsingleton (groupHomology (Rep.trivial ℤ (FundamentalGroup Y y) ℤ) 2) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_groupHomology_succ_of_subsingleton _ 1)
  exact representative ((ha z).mp (h.elim _ _))

/-- The Hopf map kills the image of every simply connected source.
Basepoint change is proved directly, so no naturality axiom is needed. -/
theorem hopf (seq : HopfSequence b o) : Hopf := by
  intro X _ _ x
  obtain ⟨a,ha,hs⟩ := seq X x
  refine ⟨a,hs,?_⟩
  intro Y _ _ f z
  obtain ⟨g,rfl⟩ := spherical seq z
  obtain ⟨k,hk,⟨h⟩⟩ := Move.move b (f.comp g) x
  rw [← push_comp,push_homotopy 2 h]
  exact ha.apply_apply_eq_zero (Quotient.mk (basedSetoid b x) ⟨k,hk⟩)

end TwoLink.External.Hurewicz
