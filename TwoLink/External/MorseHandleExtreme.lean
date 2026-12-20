module

public import TwoLink.External.MorseHandleSurgery

/-!
# The vanishing or emerging spherical component

At an extreme index one face has no points. The other is a sphere,
with no transverse coordinate. Its compactness separates it from the
old part of the level.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Face

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology Hyperbola SurgerySpace

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a d : ℝ} {S : Set X} {A : Level n f a}

lemma empty_face (F : Face 0 (n+1) A S d) (x : A.Space) : A.incl x ∈ S := by
  by_contra h
  have he := F.height_read _ (A.height x) h
  have h₀ : (F.read (A.incl x)).1 = 0 := Subsingleton.elim _ _
  simp only [height,h₀,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at he
  nlinarith [F.pos,sq_nonneg ‖(F.read (A.incl x)).2‖]

variable (F : Face (n+1) 0 A S d)

def poleParam {d : ℝ} (z : Sphere n) : E (n+1) × E 0 := (Real.sqrt d • z.val,0)

include F in
lemma pole_height (z : Sphere n) : height (poleParam (d := d) z) = -d := by
  simp [height,poleParam,norm_smul,abs_of_nonneg (Real.sqrt_nonneg d),
    norm_eq_of_mem_sphere z,Real.sq_sqrt F.pos.le]

include F in
lemma pole_width (z : Sphere n) : width (poleParam (d := d) z) < d^2 := by
  simp [width,poleParam,sq_pos_of_pos F.pos]

def sphereMap (z : Sphere n) : A.Space :=
  A.point (F.draw (poleParam (d := d) z)) (F.level _ (F.pole_height z) (F.pole_width z))

def sphereInv (y : A.Space) := unit (F.read (A.incl y)).1

lemma sphere_not_mem (z : Sphere n) : A.incl (F.sphereMap z) ∉ S :=
  F.inside _ (F.pole_height z) (F.pole_width z)

lemma sphere_left (z : Sphere n) : F.sphereInv (F.sphereMap z) = z := by
  rw [sphereInv,sphereMap,A.incl_point,F.read_draw _ (F.pole_height z) (F.pole_width z)]
  exact unit_smul z (Real.sqrt_pos_of_pos F.pos)

lemma sphere_norm {y : A.Space} (hy : A.incl y ∉ S) :
    ‖(F.read (A.incl y)).1‖ = Real.sqrt d := by
  have hh := F.height_read _ (A.height y) hy
  have h₀ : (F.read (A.incl y)).2 = 0 := Subsingleton.elim _ _
  rw [height,h₀,norm_zero] at hh
  have he : ‖(F.read (A.incl y)).1‖^2 = d := by linarith
  exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt he))

lemma sphere_right {y : A.Space} (hy : A.incl y ∉ S) :
    F.sphereMap (F.sphereInv y) = y := by
  have hp : 0 < ‖(F.read (A.incl y)).1‖ := by
    rw [F.sphere_norm hy]
    exact Real.sqrt_pos_of_pos F.pos
  have he : poleParam (d := d) (F.sphereInv y) = F.read (A.incl y) := by
    apply Prod.ext _ (Subsingleton.elim _ _)
    change Real.sqrt d • (unit _).val = _
    rw [unit_val (norm_pos_iff.mp hp),← F.sphere_norm hy,smul_inv_smul₀ hp.ne']
  apply A.injective
  rw [sphereMap,A.incl_point,he,F.draw_read _ (A.height y) hy]

variable [IsManifold (𝓡 (n+1)) ∞ X]

lemma sphere_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ F.sphereMap := by
  have : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun _ : Sphere n => Real.sqrt d) := contMDiff_const
  have hz : ContMDiff (𝓡 n) (𝓡 0) ∞ (fun _ : Sphere n => (0:E 0)) := contMDiff_const
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ,E (n+1) × E 0) ∞ (poleParam (d := d)) :=
    (hc.smul (contMDiff_coe_sphere (E := E (n+1)) (n := n))).prodMk_space hz
  intro z
  apply A.lift_smooth
  exact (F.smooth_draw _ (F.pole_height z) (F.pole_width z)).comp z (hs z)

lemma sphereInv_smooth {y : A.Space} (hy : A.incl y ∉ S) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ F.sphereInv y := by
  have hp : 0 < ‖(F.read (A.incl y)).1‖ := by
    rw [F.sphere_norm hy]
    exact Real.sqrt_pos_of_pos F.pos
  exact (unit_smooth (norm_pos_iff.mp hp)).comp y
    (contDiffAt_fst.contMDiffAt.comp y
      ((F.smooth_read _ (A.height y) hy).comp y (A.incl_smooth y)))

include F in
lemma ext_open [T2Space X] : IsOpen (A.incl ⁻¹' S) := by
  have he : (A.incl ⁻¹' S)ᶜ = range F.sphereMap := by
    ext y
    exact ⟨fun hy => ⟨_,F.sphere_right hy⟩,by rintro ⟨z,rfl⟩; exact F.sphere_not_mem z⟩
  rw [← isClosed_compl_iff,he]
  exact (isCompact_range F.sphere_smooth.continuous).isClosed

end TwoLink.External.Morse.Face
