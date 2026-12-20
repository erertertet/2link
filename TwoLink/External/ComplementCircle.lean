module

public import TwoLink.External.ComplementOriented
public import TwoLink.External.ComplementFacts
public import TwoLink.External.ComplementRadius

/-!
# Extending the normal circle bundle across the ambient sphere

Use the chosen oriented frames over the tube, pulled back by the base
projection. One additional chart covers the entire complement. Its
distinguished direction on the punctured tube is the outward radial unit
normal. This defines a circle cocycle on the ambient four-sphere.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.PlaneFrame

open scoped Topology
open TubeRadius

open Classical in
def unitValue (z : ℂ) : Circle :=
  if h : ‖z‖ = 1 then ⟨z,by
    change z ∈ Metric.sphere (0:ℂ) 1
    simpa only [Metric.mem_sphere,dist_zero_right] using h⟩ else 1

theorem unitValue_coe {z : ℂ} (h : ‖z‖ = 1) : (unitValue z : ℂ) = z := by
  simp [unitValue,h]

theorem unitValue_cont {X : Type} [TopologicalSpace X] {W : Set X} {f : X → ℂ}
    (h : ∀ x ∈ W, ‖f x‖ = 1) (hf : ∀ x ∈ W, ContinuousAt f x) :
    ContinuousOn (fun x => unitValue (f x)) W := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have hc : ContinuousOn f W := fun x hx => (hf x hx).continuousWithinAt
  exact hc.congr (fun x hx => unitValue_coe (h x hx))

abbrev Base (m : ℕ) := Fin m × Sphere 2

variable {m : ℕ} [NeZero m] {L : TwoLink m} (T : NormalTube L)

def tube : OpenPartialHomeomorph (Total T.plane) (Sphere 4) := by
  have := simplyConnected_sphere (n := 2) le_rfl
  have : Nonempty (Total T.plane) := ⟨zeroSection T.plane (Classical.arbitrary (Base m))⟩
  exact T.isOpenEmbedding.toOpenPartialHomeomorph _

theorem tube_source : (tube T).source = Set.univ := rfl

theorem image_zero (a : Base m) :
    tube T (zeroSection T.plane a) = linkMap L a := T.zero a.1 a.2

theorem zero_target (a : Base m) : linkMap L a ∈ (tube T).target := by
  rw [← image_zero T a]
  exact (tube T).map_source (by rw [tube_source]; trivial)

def base (x : Sphere 4) : Base m := ((tube T).symm x).val.1
def vec (x : Sphere 4) : E 4 := ((tube T).symm x).val.2

theorem base_zero (a : Base m) : base T (linkMap L a) = a := by
  rw [base,← image_zero T a,(tube T).left_inv (by rw [tube_source];trivial)]
  rfl

theorem off_zero {x : Sphere 4} (hx : x ∈ (tube T).target) (hn : x ∈ L.carrierᶜ) :
    vec T x ≠ 0 := by
  intro he
  have h : (tube T).symm x = zeroSection T.plane (base T x) :=
    Subtype.ext (Prod.ext rfl he)
  have hi : x = linkMap L (base T x) := by
    rw [← image_zero T,← h,(tube T).right_inv hx]
  exact hn (Set.mem_iUnion.mpr ⟨(base T x).1,(base T x).2,hi.symm⟩)

def radial (x : Sphere 4) : E 4 := ‖vec T x‖⁻¹ • vec T x

theorem radial_mem (x : Sphere 4) : radial T x ∈ T.plane (base T x) :=
  Submodule.smul_mem _ _ ((tube T).symm x).property

variable (A : Oriented T.plane)

def domains : Option (Base m) → Set (Sphere 4)
  | none => L.carrierᶜ
  | some i => (tube T).target ∩ base T ⁻¹' A.U i

theorem domains_open (i : Option (Base m)) : IsOpen (domains T A i) := by
  cases i with
  | none => exact isOpen_complement L
  | some i =>
    exact (tube T).symm.isOpen_inter_preimage
      ((A.ho i).preimage continuous_subtypeVal.fst)

theorem domains_cover (x : Sphere 4) : ∃ i, x ∈ domains T A i := by
  by_cases hx : x ∈ L.carrier
  · obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨some (base T _),zero_target T (i,y),A.center _⟩
  exact ⟨none,hx⟩

theorem valid {i : Base m} {x : Sphere 4} (hi : x ∈ domains T A (some i)) :
    plane (A.F i (base T x)) = T.plane (base T x) :=
  A.valid i _ hi.2

def rotation (i j : Base m) (x : Sphere 4) : Circle :=
  unitValue (angle (A.F i (base T x)) (A.F j (base T x)))

def direction (i : Base m) (x : Sphere 4) : Circle :=
  unitValue (coord (A.F i (base T x)) (radial T x))

def transition : Option (Base m) → Option (Base m) → Sphere 4 → Circle
  | none, none => fun _ => 1
  | some i, some j => rotation T A i j
  | some i, none => direction T A i
  | none, some j => fun x => (direction T A j x)⁻¹

variable {T A} {i j k : Base m} {x : Sphere 4}

theorem rotation_coe (hi : x ∈ domains T A (some i)) (hj : x ∈ domains T A (some j)) :
    (rotation T A i j x : ℂ) = angle (A.F i (base T x)) (A.F j (base T x)) :=
  unitValue_coe (angle_norm ((valid T A hi).trans (valid T A hj).symm))

theorem direction_norm (hi : x ∈ domains T A (some i)) (hx : x ∈ domains T A none) :
    ‖coord (A.F i (base T x)) (radial T x)‖ = 1 := by
  have h : radial T x ∈ plane (A.F i (base T x)) :=
    (valid T A hi).symm ▸ radial_mem T x
  rw [coord_norm h]
  exact norm_smul_inv_norm (𝕜 := ℝ) (off_zero T hi.1 hx)

theorem direction_apply (hi : x ∈ domains T A (some i)) (hx : x ∈ domains T A none) :
    A.F i (base T x) (direction T A i x) = radial T x := by
  rw [direction,unitValue_coe (direction_norm hi hx)]
  exact apply_coord ((valid T A hi).symm ▸ radial_mem T x)

theorem rotation_apply (hi : x ∈ domains T A (some i)) (hj : x ∈ domains T A (some j)) (z : ℂ) :
    A.F i (base T x) ((rotation T A i j x : ℂ) * z) = A.F j (base T x) z := by
  rw [rotation_coe hi hj]
  exact A.compat i j _ hi.2 hj.2 z

theorem rotation_mul (hi : x ∈ domains T A (some i)) (hj : x ∈ domains T A (some j))
    (hk : x ∈ domains T A (some k)) :
    rotation T A i j x * rotation T A j k x = rotation T A i k x := by
  apply Circle.ext
  rw [Circle.coe_mul]
  apply (A.F i (base T x)).injective
  rw [rotation_apply hi hj,rotation_coe hj hk,rotation_coe hi hk,
    angle_one ((valid T A hj).trans (valid T A hk).symm),
    angle_one ((valid T A hi).trans (valid T A hk).symm)]

theorem rotation_direction (hi : x ∈ domains T A (some i)) (hj : x ∈ domains T A (some j))
    (hx : x ∈ domains T A none) :
    rotation T A i j x * direction T A j x = direction T A i x := by
  apply Circle.ext
  rw [Circle.coe_mul]
  apply (A.F i (base T x)).injective
  rw [rotation_apply hi hj,direction_apply hj hx,direction_apply hi hx]

variable (T A)

theorem transition_mul (i j k : Option (Base m)) (x : Sphere 4)
    (hi : x ∈ domains T A i) (hj : x ∈ domains T A j) (hk : x ∈ domains T A k) :
    transition T A i j x * transition T A j k x = transition T A i k x := by
  cases i <;> cases j <;> cases k <;> simp only [transition,one_mul,mul_one,inv_mul_cancel]
  · rw [← rotation_direction hj hk hi,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  · rw [← rotation_direction hi hk hj,mul_inv_cancel_right]
  · exact rotation_direction hi hj hk
  · exact rotation_mul hi hj hk

theorem base_cont {x : Sphere 4} (hx : x ∈ (tube T).target) : ContinuousAt (base T) x :=
  (continuous_subtypeVal.continuousAt.comp ((tube T).continuousAt_symm hx)).fst

theorem radial_cont {x : Sphere 4} (hx : x ∈ (tube T).target) (hn : x ∈ L.carrierᶜ) :
    ContinuousAt (radial T) x := by
  have hv : ContinuousAt (vec T) x := (continuous_subtypeVal.continuousAt.comp ((tube T).continuousAt_symm hx)).snd
  exact (hv.norm.inv₀ (norm_ne_zero_iff.mpr (off_zero T hx hn))).smul hv

theorem direction_cont (i : Base m) :
    ContinuousOn (direction T A i) (domains T A (some i) ∩ domains T A none) := by
  apply unitValue_cont
  · exact fun x h => direction_norm h.1 h.2
  intro x hx
  exact (A.smooth _ _ hx.1.2).coord (base_cont T hx.1.1) rfl (radial_cont T hx.1.1 hx.2)

theorem transition_cont (i j : Option (Base m)) :
    ContinuousOn (transition T A i j) (domains T A i ∩ domains T A j) := by
  cases i with
  | none =>
    cases j with
    | none => exact continuousOn_const
    | some j =>
      rw [Set.inter_comm]
      exact (direction_cont T A j).inv
  | some i =>
    cases j with
    | none => exact direction_cont T A i
    | some j =>
      apply unitValue_cont
      · intro x hx
        exact angle_norm ((valid T A hx.1).trans (valid T A hx.2).symm)
      · intro x hx
        exact ((A.smooth i _ hx.1.2).angle (A.smooth j _ hx.2.2)).comp
          (x := x) (f := base T) (base_cont T hx.1.1)

theorem zero_mem {i y : Base m} (hy : y ∈ A.U i) :
    linkMap L y ∈ domains T A (some i) :=
  ⟨zero_target T y, by change base T (linkMap L y) ∈ A.U i; rwa [base_zero]⟩

/-- Pull a solution of the ambient circle cocycle back along the link.
These functions turn the local frames into one global frame. -/
theorem compatible_values (h : CircleTriviality (Sphere 4)) :
    ∃ b : Base m → Base m → Circle, (∀ i, ContinuousOn (b i) (A.U i)) ∧
      ∀ i j y, y ∈ A.U i → y ∈ A.U j →
        angle (A.F i y) (A.F j y) * (b j y : ℂ) = (b i y : ℂ) := by
  obtain ⟨s,hs,he⟩ := h _ (domains T A) (domains_open T A) (domains_cover T A)
    (transition T A) (transition_cont T A) (transition_mul T A)
  refine ⟨fun i y => s (some i) (linkMap L y),?_,?_⟩
  · exact fun i => (hs (some i)).comp (linkMap_closedEmbedding L).continuous.continuousOn
      (fun _ hy => zero_mem T A hy)
  · intro i j y hi hj
    have hi' := zero_mem T A hi
    have hj' := zero_mem T A hj
    have hc := congrArg (fun z : Circle => (z : ℂ)) (he _ _ _ hi' hj')
    rw [Circle.coe_mul,transition,rotation_coe hi' hj',base_zero] at hc
    exact hc

end TwoLink.External.PlaneFrame
