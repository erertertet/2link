module

public import TwoLink.External.ComplementBundle
public import TwoLink.External.CircleAtlas

/-!
# Orientation of a real two-frame

An orthonormal frame on a plane is a real-linear isometry with source ℂ.
On a common plane, two such frames differ by multiplication by a unit
complex number and possibly complex conjugation. The latter choice is a
sign. The signs multiply on triple intersections.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.PlaneFrame

open scoped RealInnerProductSpace ComplexConjugate Topology

abbrev Basis := ℂ →ₗᵢ[ℝ] E 4

def plane (e : Basis) := LinearMap.range e.toLinearMap

def coord (e : Basis) (v : E 4) : ℂ := ⟨⟪e 1,v⟫, ⟪e Complex.I,v⟫⟩

@[simp] theorem coord_apply (e : Basis) (z : ℂ) : coord e (e z) = z := by
  apply Complex.ext <;> simp [coord,e.inner_map_map,Complex.inner]

theorem apply_coord {e : Basis} {v : E 4} (hv : v ∈ plane e) : e (coord e v) = v := by
  obtain ⟨z,hz⟩ := hv
  change e z = v at hz
  rw [← hz,coord_apply]

theorem coord_norm {e : Basis} {v : E 4} (hv : v ∈ plane e) : ‖coord e v‖ = ‖v‖ := by
  exact (e.norm_map _).symm.trans (congrArg norm (apply_coord hv))

theorem mem (e : Basis) (z : ℂ) : e z ∈ plane e := ⟨z,rfl⟩

def angle (e f : Basis) := coord e (f 1)

theorem angle_norm {e f : Basis} (h : plane e = plane f) : ‖angle e f‖ = 1 := by
  have hf : f 1 ∈ plane e := h.symm ▸ mem f 1
  exact (coord_norm hf).trans ((f.norm_map _).trans norm_one)

theorem angle_one {e f : Basis} (h : plane e = plane f) : e (angle e f) = f 1 :=
  apply_coord (h.symm ▸ mem f 1)

def twist (s : ℤˣ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if s = 1 then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE

@[simp] theorem twist_pos (z : ℂ) : twist 1 z = z := by simp [twist]
@[simp] theorem twist_neg (z : ℂ) : twist (-1) z = conj z := by
  rw [twist,ite_eq_right (by decide)]
  rfl

@[simp] theorem twist_one (s : ℤˣ) : twist s 1 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

theorem twist_mul (s : ℤˣ) (z w : ℂ) : twist s (z*w) = twist s z * twist s w := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

theorem twist_comp (s t : ℤˣ) (z : ℂ) : twist s (twist t z) = twist (s*t) z := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp

theorem twist_inj {s t : ℤˣ} (h : twist s Complex.I = twist t Complex.I) : s = t := by
  have he := congrArg Complex.im h
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> norm_num at he <;> rfl

private theorem unit_orthogonal {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ⟪a,b⟫ = 0) : b = a * Complex.I ∨ b = -(a * Complex.I) := by
  let z := b * conj a
  have hz : z.re = 0 := by simpa only [Complex.inner] using h
  have hn : ‖z‖ = 1 := by simp [z,ha,hb]
  have hm := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,hz,hn] at hm
  have hi : z.im = 1 ∨ z.im = -1 := by
    have : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have he : a * z = b := by
    rw [show a * z = b * (a * conj a) by unfold z; ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,ha]
    simp
  rcases hi with hi | hi
  · have hu : z = Complex.I := Complex.ext hz hi
    exact Or.inl (by rw [← hu,he])
  · have hu : z = -Complex.I := by apply Complex.ext <;> simp [hz,hi]
    exact Or.inr (by rw [hu,mul_neg] at he; exact he.symm)

def sign (e f : Basis) : ℤˣ :=
  if e (angle e f * Complex.I) = f Complex.I then 1 else -1

theorem compare_I {e f : Basis} (h : plane e = plane f) :
    e (angle e f * twist (sign e f) Complex.I) = f Complex.I := by
  have hv : f Complex.I ∈ plane e := h.symm ▸ mem f _
  have hn : ‖coord e (f Complex.I)‖ = 1 :=
    (coord_norm hv).trans ((f.norm_map _).trans Complex.norm_I)
  have hi : ⟪angle e f,coord e (f Complex.I)⟫ = 0 := by
    rw [← e.inner_map_map,angle_one h,apply_coord hv,f.inner_map_map]
    simp [Complex.inner]
  rw [sign]
  split
  next hp => simpa using hp
  next hn' =>
    rcases unit_orthogonal (angle_norm h) hn hi with hp | hp
    · exact (hn' ((congrArg e hp.symm).trans (apply_coord hv))).elim
    · rw [twist_neg,Complex.conj_I,mul_neg,← hp]
      exact apply_coord hv

theorem compare {e f : Basis} (h : plane e = plane f) (z : ℂ) :
    e (angle e f * twist (sign e f) z) = f z := by
  have hz : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul]
  conv_lhs => rw [hz,map_add,map_smul,map_smul,twist_one,mul_add,mul_smul_comm,
    mul_one,mul_smul_comm,map_add,map_smul,map_smul,angle_one h,compare_I h]
  rw [← map_smul,← map_smul,← map_add,← hz]

theorem sign_mul {e f g : Basis} (h : plane e = plane f) (k : plane f = plane g) :
    sign e f * sign f g = sign e g := by
  have he : angle e f * twist (sign e f) (angle f g) = angle e g := by
    apply e.injective
    rw [compare h,angle_one k,angle_one (h.trans k)]
  apply twist_inj
  apply mul_left_cancel₀ (show angle e g ≠ 0 from norm_ne_zero_iff.mp
    (by rw [angle_norm (h.trans k)]; exact one_ne_zero))
  apply e.injective
  rw [compare_I (h.trans k),← he,← twist_comp,mul_assoc,← twist_mul,compare h,compare_I k]

def reorient (e : Basis) (s : ℤˣ) : Basis := e.comp (twist s).toLinearIsometry

theorem reorient_plane (e : Basis) (s : ℤˣ) : plane (reorient e s) = plane e := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨twist s z,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := (twist s).surjective z
    exact ⟨w,rfl⟩

theorem reorient_compare {e f : Basis} (h : plane e = plane f)
    {s t : ℤˣ} (hs : sign e f * t = s) (z : ℂ) :
    reorient e s (angle (reorient e s) (reorient f t) * z) = reorient f t z := by
  have he : plane (reorient e s) = plane (reorient f t) := by
    rw [reorient_plane,reorient_plane,h]
  have he' : twist s (angle (reorient e s) (reorient f t)) = angle e f := by
    apply e.injective
    apply Eq.trans (angle_one he)
    change f (twist t 1) = e (angle e f)
    rw [twist_one,angle_one h]
  change e (twist s _) = f (twist t z)
  rw [twist_mul,he',← hs,← twist_comp,compare h]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Joint continuity of the frame and its argument at a base point. -/
def Varies (F : X → Basis) (x : X) : Prop :=
  ∀ z : ℂ, ContinuousAt (fun p : X × ℂ => F p.1 p.2) (x,z)

theorem Varies.eval {F : X → Basis} {x : X} (h : Varies F x)
    {y : Y} {s : Y → X} (hs : ContinuousAt s y) (hx : s y = x)
    {z : Y → ℂ} (hz : ContinuousAt z y) :
    ContinuousAt (fun t => F (s t) (z t)) y := by
  subst x
  exact (h (z y)).comp (x := y) (f := fun t => (s t,z t)) (hs.prodMk hz)

theorem Varies.const {F : X → Basis} {x : X} (h : Varies F x) (z : ℂ) :
    ContinuousAt (fun t => F t z) x := h.eval continuousAt_id rfl continuousAt_const

theorem Varies.coord {F : X → Basis} {x : X} (h : Varies F x)
    {y : Y} {s : Y → X} (hs : ContinuousAt s y) (hx : s y = x)
    {v : Y → E 4} (hv : ContinuousAt v y) :
    ContinuousAt (fun t => coord (F (s t)) (v t)) y := by
  have h₁ := h.eval hs hx (continuousAt_const (y := (1:ℂ)))
  have h₂ := h.eval hs hx (continuousAt_const (y := Complex.I))
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    ((h₁.inner hv).prodMk (h₂.inner hv)))

theorem Varies.angle {F H : X → Basis} {x : X} (h : Varies F x) (k : Varies H x) :
    ContinuousAt (fun t => angle (F t) (H t)) x :=
  h.coord continuousAt_id rfl (k.const 1)

theorem sign_cont {F H : X → Basis} {x : X} (h : Varies F x) (k : Varies H x)
    (hp : ∀ᶠ y in 𝓝 x, plane (F y) = plane (H y)) :
    ContinuousAt (fun t => sign (F t) (H t)) x := by
  let r (s : ℤˣ) (y : X) := F y (angle (F y) (H y) * twist s Complex.I)
  have hr (s : ℤˣ) : ContinuousAt (r s) x :=
    h.eval continuousAt_id rfl ((h.angle k).mul continuousAt_const)
  have unique (s : ℤˣ) (hs : r s x = H x Complex.I) : s = sign (F x) (H x) := by
    have hx := hp.self_of_nhds
    apply twist_inj
    apply mul_left_cancel₀ (show angle (F x) (H x) ≠ 0 from
      norm_ne_zero_iff.mp (by rw [angle_norm hx]; exact one_ne_zero))
    exact (F x).injective (hs.trans (compare_I hx).symm)
  let s := sign (F x) (H x)
  have hne : r (-s) x ≠ H x Complex.I := by
    intro he
    have hu : -s = s := unique _ he
    rcases Int.units_eq_one_or s with h | h <;> rw [h] at hu <;> revert hu <;> decide
  have hn := ((hr (-s)).prodMk (k.const Complex.I)).eventually_mem
    ((isOpen_ne_fun (continuous_fst (Y := E 4)) continuous_snd).mem_nhds hne)
  apply (continuousAt_const (y := s)).congr_of_eventuallyEq
  filter_upwards [hp,hn] with y hy hn'
  have hc : sign (F y) (H y) = s ∨ sign (F y) (H y) = -s := by
    rcases Int.units_eq_one_or s with h | h <;> rw [h] <;>
      rcases Int.units_eq_one_or (sign (F y) (H y)) with h | h <;> simp [h]
  exact hc.resolve_right fun he => hn' (by
    rw [← he]
    exact compare_I hy)

theorem Varies.reorient {F : X → Basis} {x : X} (h : Varies F x)
    {s : X → ℤˣ} (hs : ContinuousAt s x) :
    Varies (fun y => reorient (F y) (s y)) x := by
  intro z
  have he : ∀ᶠ y in 𝓝 x, s y = s x := hs.eventually_mem
    ((isOpen_discrete {s x}).mem_nhds (Set.mem_singleton _))
  have h₀ := h.eval (continuous_fst.continuousAt (x := (x,z))) rfl
    ((twist (s x)).continuous.continuousAt.comp continuous_snd.continuousAt)
  apply h₀.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually he] with p hp
  change F p.1 (twist (s p.1) p.2) = _
  rw [hp]
  rfl

end TwoLink.External.PlaneFrame
