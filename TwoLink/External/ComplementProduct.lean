module

public import TwoLink.External.ComplementCircle
public import TwoLink.External.ComplementNormalTube
public import TwoLink.External.VKExtension

/-!
# From a circle trivialization to disjoint product tubes

The sections of the ambient circle atlas rotate the oriented local
frames so that they agree on the base. The common frame gives an
explicit homeomorphism from the product onto the normal bundle. Its
composition with the normal embedding is the desired tubular chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

namespace PlaneFrame

open TubeRadius

def rotate (e : Basis) (c : Circle) : Basis where
  toFun z := e ((c : ℂ) * z)
  map_add' x y := by rw [mul_add,map_add]
  map_smul' r z := by rw [mul_smul_comm,map_smul]; rfl
  norm_map' z := by
    change ‖e ((c : ℂ) * z)‖ = ‖z‖
    rw [e.norm_map,norm_mul,Circle.norm_coe,one_mul]

theorem rotate_plane (e : Basis) (c : Circle) : plane (rotate e c) = plane e := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(c : ℂ) * z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(c : ℂ)⁻¹ * z,congrArg e (mul_inv_cancel_left₀ (Circle.coe_ne_zero c) z)⟩

variable {m : ℕ} {L : TwoLink m}

theorem global_frame [NeZero m] (h : CircleTriviality (Sphere 4)) (T : NormalTube L) :
    ∃ F : Base m → Basis, (∀ x, Varies F x) ∧ ∀ x, plane (F x) = T.plane x := by
  obtain ⟨A⟩ := orient T
  obtain ⟨b,hb,he⟩ := compatible_values T A h
  let F (x : Base m) := rotate (A.F x x) (b x x)
  have hF (i y : Base m) (hy : y ∈ A.U i) (z : ℂ) :
      F y z = A.F i y ((b i y : ℂ) * z) := by
    change A.F y y ((b y y : ℂ) * z) = _
    rw [← he i y y hy (A.center y),mul_assoc,A.compat i y y hy (A.center y)]
  refine ⟨F,?_,fun x => (rotate_plane _ _).trans (A.valid x x (A.center x))⟩
  intro x z
  have hx := A.center x
  have hc : ContinuousAt (fun p : Base m × ℂ => (b x p.1 : ℂ)) (x,z) :=
    continuous_subtypeVal.continuousAt.comp
      (((hb x).continuousAt ((A.ho x).mem_nhds hx)).comp (x := (x,z))
        (f := Prod.fst) continuous_fst.continuousAt)
  have hf := (A.smooth x x hx).eval (continuous_fst.continuousAt (x := (x,z))) rfl
    (hc.mul continuous_snd.continuousAt)
  apply hf.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually_mem ((A.ho x).mem_nhds hx)] with p hp
  exact hF x p.1 hp p.2

variable {P : Base m → Submodule ℝ (E 4)}

/-- Evaluate a global complex frame on Euclidean coordinates, with the
two real inner products as inverse coordinates. -/
def trivialize (F : Base m → Basis) (hc : ∀ x, Varies F x) (hp : ∀ x, plane (F x) = P x) :
    (Base m × E 2) ≃ₜ Total P where
  toFun p := ⟨(p.1,F p.1 (Complex.orthonormalBasisOneI.repr.symm p.2)),
    (hp p.1) ▸ mem _ _⟩
  invFun p := (p.val.1, Complex.orthonormalBasisOneI.repr (coord (F p.val.1) p.val.2))
  left_inv p := Prod.ext rfl (by simp only [coord_apply, LinearIsometryEquiv.apply_symm_apply])
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact apply_coord ((hp p.val.1).symm ▸ p.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_fst
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hc p.1).eval continuous_fst.continuousAt rfl
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_snd).continuousAt
  continuous_invFun := by
    apply Continuous.prodMk continuous_subtypeVal.fst
    apply Continuous.comp Complex.orthonormalBasisOneI.repr.continuous
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hc p.val.1).coord continuous_subtypeVal.fst.continuousAt rfl
      continuous_subtypeVal.snd.continuousAt

theorem trivialize_zero (F : Base m → Basis) (hc : ∀ x, Varies F x)
    (hp : ∀ x, plane (F x) = P x) (x : Base m) :
    trivialize F hc hp (x,0) = zeroSection P x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change F x (Complex.orthonormalBasisOneI.repr.symm 0) = 0
  rw [map_zero,map_zero]

end PlaneFrame

open PlaneFrame

theorem productTube_of_triviality (h : CircleTriviality (Sphere 4)) {m : ℕ} [NeZero m]
    {L : TwoLink m} (T : NormalTube L) : Nonempty (ProductTube L) := by
  have := simplyConnected_sphere (n := 2) le_rfl
  obtain ⟨F,hc,hp⟩ := global_frame h T
  let e := trivialize F hc hp
  have hg := T.isOpenEmbedding.comp e.isOpenEmbedding
  refine ⟨⟨hg.toOpenPartialHomeomorph _, rfl, ?_⟩⟩
  intro i x
  change T.chart (trivialize F hc hp ((i,x),0)) = _
  rw [trivialize_zero]
  exact T.zero i x

theorem productTube (h : CircleTriviality (Sphere 4)) (m : ℕ) (hm : 2 ≤ m)
    (L : TwoLink m) : Nonempty (ProductTube L) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨T⟩ := normalTube hm L
  exact productTube_of_triviality h T

theorem complementFacts_of_circle (alex : AlexanderSpheres) (hur : DegreeOne)
    (hopf : HopfSurjection) (h : CircleTriviality (Sphere 4)) :
    ComplementFacts :=
  complementFacts_of_tubes alex hur hopf (productTube h)

end TwoLink.External
