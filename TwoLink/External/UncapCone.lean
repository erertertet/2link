module

public import TwoLink.External.UncapGerm
public import TwoLink.External.FrameSphere

/-!
# Radial inversion and the cone on a smooth link

On the punctured vector space, direction and radius are smooth
coordinates. Using reciprocal radius yields an immersion on each
punctured cone preserving the original angular parametrization.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Uncap

open Set Topology Metric Function Filter Manifold FrameTube
open scoped ContDiff Manifold

variable {n m : ℕ}

local instance : Fact (Module.finrank ℝ (E (n+1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩

def polar (z : E (n+1)) : Sphere n × ℝ := (angle z,‖z‖)

def out (p : Sphere n × ℝ) : E (n+1) := p.2 • p.1.val

def reciprocal (p : Sphere n × ℝ) : E (n+1) := p.2⁻¹ • p.1.val

lemma angle_smul (x : Sphere n) {r : ℝ} (hr : 0 < r) : angle (r • x.val) = x := by
  apply Subtype.ext
  rw [angle_val (smul_ne_zero hr.ne' (sphere_nonzero x)),FrameTube.normalize,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp x.property,mul_one,
    inv_smul_smul₀ hr.ne']

lemma out_polar {z : E (n+1)} (hz : z ≠ 0) : out (polar z) = z := by
  change ‖z‖ • (angle z).val = z
  rw [angle_val hz,FrameTube.normalize,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

lemma polar_out (p : Sphere n × ℝ) (h : 0 < p.2) : polar (out p) = p := by
  rw [out,polar,angle_smul _ h,norm_smul,Real.norm_eq_abs,abs_of_pos h,
    mem_sphere_zero_iff_norm.mp p.1.property,mul_one]

lemma reciprocal_ne (p : Sphere n × ℝ) (h : 0 < p.2) : reciprocal p ≠ 0 :=
  smul_ne_zero (inv_ne_zero h.ne') (sphere_nonzero p.1)

lemma polar_reciprocal (p : Sphere n × ℝ) (h : 0 < p.2) :
    polar (reciprocal p) = (p.1,p.2⁻¹) :=
  polar_out (p.1,p.2⁻¹) (inv_pos.mpr h)

lemma polar_smooth {z : E (n+1)} (hz : z ≠ 0) :
    ContMDiffAt (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞ polar z :=
  (angle_smooth hz).prodMk ((contDiffAt_norm ℝ hz).contMDiffAt)

lemma polar_regular {z : E (n+1)} (hz : z ≠ 0) :
    IsDiffImmersionAt (𝓡 (n+1)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) polar z := by
  have hs : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) ∞ out :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  apply IsDiffImmersionAt.of_comp ((polar_smooth hz).mdifferentiableAt (by simp))
    ((hs _).mdifferentiableAt (by simp))
  have hi : IsDiffImmersionAt (𝓡 (n+1)) (𝓡 (n+1)) id z := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact injective_id
  apply hi.congr
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show z ∈ ({0} : Set (E (n+1)))ᶜ from hz)] with x hx
  exact out_polar hx

lemma out_regular (p : Sphere n × ℝ) (h : 0 < p.2) :
    IsDiffImmersionAt ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) out p := by
  have hs : ContMDiff ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) ∞ out :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  have hn : out p ≠ 0 := smul_ne_zero h.ne' (sphere_nonzero p.1)
  apply IsDiffImmersionAt.of_comp ((hs _).mdifferentiableAt (by simp))
    ((polar_smooth hn).mdifferentiableAt (by simp))
  have hi : IsDiffImmersionAt ((𝓡 n).prod 𝓘(ℝ,ℝ)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) id p := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact injective_id
  apply hi.congr
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with x hx
  exact polar_out _ hx

def invert (z : E (n+1)) := reciprocal (polar z)

lemma invert_ne {z : E (n+1)} (hz : z ≠ 0) : invert z ≠ 0 :=
  reciprocal_ne _ (norm_pos_iff.mpr hz)

lemma invert_norm {z : E (n+1)} (hz : z ≠ 0) : ‖invert z‖ = ‖z‖⁻¹ :=
  congrArg Prod.snd (polar_reciprocal (polar z) (norm_pos_iff.mpr hz))

lemma invert_out (p : Sphere n × ℝ) (h : 0 < p.2) : invert (out p) = reciprocal p := by
  rw [invert,polar_out p h]

lemma invert_invert {z : E (n+1)} (hz : z ≠ 0) : invert (invert z) = z := by
  rw [invert,invert,polar_reciprocal _ (norm_pos_iff.mpr hz)]
  change (‖z‖⁻¹)⁻¹ • (angle z).val = _
  rw [inv_inv]
  exact out_polar hz

lemma invert_smooth {z : E (n+1)} (hz : z ≠ 0) : ContDiffAt ℝ ∞ invert z := by
  have hn : ContDiffAt ℝ ∞ norm z := contDiffAt_norm ℝ hz
  have hs := (hn.inv (norm_ne_zero_iff.mpr hz)).smul (normalize_smooth hz)
  apply hs.congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show z ∈ ({0} : Set (E (n+1)))ᶜ from hz)] with x hx
  change ‖x‖⁻¹ • (angle x).val = ‖x‖⁻¹ • FrameTube.normalize x
  rw [angle_val hx]

lemma invert_regular {z : E (n+1)} (hz : z ≠ 0) :
    IsDiffImmersionAt (𝓡 (n+1)) (𝓡 (n+1)) invert z := by
  apply IsDiffImmersionAt.of_comp ((invert_smooth hz).contMDiffAt.mdifferentiableAt (by simp))
    ((invert_smooth (invert_ne hz)).contMDiffAt.mdifferentiableAt (by simp))
  have hi : IsDiffImmersionAt (𝓡 (n+1)) (𝓡 (n+1)) id z := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact injective_id
  apply hi.congr
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show z ∈ ({0} : Set (E (n+1)))ᶜ from hz)] with x hx
  exact invert_invert hx

variable (L : TwoLink m) (i : Fin m)

def axis (x : E 3) : Sphere 4 × ℝ := (L.component i (angle x),‖x‖)

def ray (x : E 3) := reciprocal (axis L i x)

lemma axis_smooth {x : E 3} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) ((𝓡 4).prod 𝓘(ℝ,ℝ)) ∞ (axis L i) x :=
  (((L.smoothEmbedding i).contMDiff _).comp x (angle_smooth hx)).prodMk
    ((contDiffAt_norm ℝ hx).contMDiffAt)

lemma axis_regular {x : E 3} (hx : x ≠ 0) :
    IsDiffImmersionAt (𝓡 3) ((𝓡 4).prod 𝓘(ℝ,ℝ)) (axis L i) x := by
  have hi : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) id ‖x‖ := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_id]
    exact injective_id
  have he := ((L.smoothEmbedding i).isImmersion.isImmersionAt (angle x)).isDiffImmersionAt
    (by simp)
  exact (he.prodMap hi).comp (f := polar) (polar_regular hx)

lemma ray_eq (x : E 3) : ray L i x = ‖x‖⁻¹ • (L.component i (angle x)).val := rfl

lemma ray_ne {x : E 3} (hx : x ≠ 0) : ray L i x ≠ 0 :=
  reciprocal_ne _ (norm_pos_iff.mpr hx)

lemma ray_norm {x : E 3} (hx : x ≠ 0) : ‖ray L i x‖ = ‖x‖⁻¹ :=
  congrArg Prod.snd (polar_reciprocal (axis L i x) (norm_pos_iff.mpr hx))

lemma ray_near {x : E 3} (hx : x ≠ 0) :
    ray L i =ᶠ[𝓝 x] invert ∘ out ∘ axis L i := by
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show x ∈ ({0} : Set (E 3))ᶜ from hx)] with y hy
  exact (invert_out (axis L i y) (norm_pos_iff.mpr hy)).symm

lemma ray_smooth {x : E 3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (ray L i) x := by
  have hs : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ℝ)) (𝓡 5) ∞ out :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  have hn : out (axis L i x) ≠ 0 :=
    smul_ne_zero (norm_ne_zero_iff.mpr hx) (sphere_nonzero _)
  have ha := (hs _).comp x (axis_smooth L i hx)
  exact ((invert_smooth hn).comp x (contMDiffAt_iff_contDiffAt.mp ha)).congr_of_eventuallyEq
    (ray_near L i hx)

lemma ray_regular {x : E 3} (hx : x ≠ 0) :
    IsDiffImmersionAt (𝓡 3) (𝓡 5) (ray L i) x := by
  have hn : out (axis L i x) ≠ 0 :=
    smul_ne_zero (norm_ne_zero_iff.mpr hx) (sphere_nonzero _)
  have he := (out_regular (axis L i x) (norm_pos_iff.mpr hx)).comp (axis_regular L i hx)
  exact ((invert_regular hn).comp (f := out ∘ axis L i) he).congr (ray_near L i hx)

lemma ray_injective {i j : Fin m} {x y : E 3} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : ray L i x = ray L j y) : i = j ∧ x = y := by
  have hr : ‖x‖ = ‖y‖ := inv_injective
    ((ray_norm L i hx).symm.trans ((congrArg norm he).trans (ray_norm L j hy)))
  have hl : L.component i (angle x) = L.component j (angle y) := by
    rw [ray_eq,ray_eq,hr] at he
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr hy)) he)
  have hij : i = j := by
    by_contra h
    exact disjoint_left.mp (L.disjoint h) (mem_range_self _) ⟨_,hl.symm⟩
  subst j
  refine ⟨rfl,?_⟩
  have h := (L.smoothEmbedding i).isEmbedding.injective hl
  have hp : polar x = polar y := Prod.ext h hr
  exact (out_polar hx).symm.trans ((congrArg out hp).trans (out_polar hy))

end TwoLink.External.Uncap
