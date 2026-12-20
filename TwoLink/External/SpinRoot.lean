module

public import TwoLink.External.SpinRotation
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Square roots of nonvanishing loops

Lift to the real line. After one period the chosen square root agrees
with itself everywhere, or with its negative everywhere. In the latter
case multiplication by a half turn makes it periodic. The descended root
is smooth by the inverse function theorem for the squaring map.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Spin

open Set Filter Function Manifold FrameTube
open scoped ContDiff Manifold Topology Real

def phase (x : Sphere 1) : Circle := ⟨unit x,by
  change unit x ∈ Metric.sphere (0:ℂ) 1
  simp [unit_norm]⟩

def vector (z : Circle) : Sphere 1 :=
  ⟨Complex.orthonormalBasisOneI.repr z.val,by simp⟩

lemma phase_vector (z : Circle) : phase (vector z) = z :=
  Subtype.ext (plane.apply_symm_apply _)

lemma vector_phase (x : Sphere 1) : vector (phase x) = x :=
  Subtype.ext (plane.symm_apply_apply _)

lemma phase_cont : Continuous phase :=
  unit_smooth.continuous.subtype_mk _

lemma vector_cont : Continuous vector :=
  (plane.symm.continuous.comp continuous_subtypeVal).subtype_mk _

lemma unit_vector (z : Circle) : unit (vector z) = z.val :=
  congrArg Subtype.val (phase_vector z)

lemma descend {r : ℝ → ℂ} (hc : Continuous r) (hp : Periodic r (2*π)) :
    ∃ v : Sphere 1 → ℂ, Continuous v ∧ ∀ t, v (vector (Circle.exp t)) = r t := by
  let s := fun z : Circle => r z.val.arg
  have hs (t) : s (Circle.exp t) = r t := by
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
    rw [show s (Circle.exp t) = r (Circle.exp t).val.arg from rfl,hn,← zsmul_eq_mul]
    exact hp.zsmul n t
  have ho := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  have h : Continuous s := (ho.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.mpr (by rw [show s ∘ Circle.exp = r from funext hs]; exact hc)
  exact ⟨s ∘ phase,h.comp phase_cont,fun t => by rw [comp_apply,phase_vector,hs]⟩

lemma root_sign {r s : ℝ → ℂ} (hr : Continuous r) (hs : Continuous s)
    (hn : ∀ t, r t ≠ 0) (he : ∀ t, s t ^ 2 = r t ^ 2) :
    (∀ t, s t = r t) ∨ ∀ t, s t = -r t := by
  let S := {t | s t = r t}
  have h (t) := sq_eq_sq_iff_eq_or_eq_neg.mp (he t)
  have heq : Sᶜ = {t | s t = -r t} := by
    ext t
    refine ⟨(h t).resolve_left,fun h₁ h₂ => ?_⟩
    exact hn t (neg_eq_self.mp (h₁.symm.trans h₂))
  have hS : IsClopen S := ⟨isClosed_eq hs hr,isClosed_compl_iff.mp (by
    rw [heq]; exact isClosed_eq hs hr.neg)⟩
  rcases S.eq_empty_or_nonempty with h'|h'
  · exact Or.inr fun t => (h t).resolve_left fun he => notMem_empty t (h' ▸ (show t ∈ S from he))
  · exact Or.inl fun t => show t ∈ S from (hS.eq_univ h').symm ▸ mem_univ _

lemma half_sq (t : ℝ) : (Circle.exp (t/2)).val ^ 2 = (Circle.exp t).val := by
  rw [sq,← Circle.coe_mul,← Circle.exp_add,add_halves]

lemma half_neg (t : ℝ) : (Circle.exp ((t+2*π)/2)).val = -(Circle.exp (t/2)).val := by
  rw [show (t+2*π)/2 = t/2 + π by ring,Circle.exp_add,Circle.coe_mul,
    Circle.coe_exp π,Complex.exp_pi_mul_I,mul_neg_one]

def Root (q : Sphere 1 → ℂ) : Prop :=
  ∃ r : Sphere 1 → ℂ, Continuous r ∧ ∀ x, r x ^ 2 = q x

theorem root_choice {q : Sphere 1 → ℂ} (hc : Continuous q) (hn : ∀ x, q x ≠ 0) :
    Root q ∨ Root (fun x => q x * unit x) := by
  let a := fun t => vector (Circle.exp t)
  have ha : Continuous a := vector_cont.comp Circle.exp.continuous
  have hu : IsSimplyConnected (univ : Set ℝ) := by
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).contractibleSpace univ_nonempty
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set ℝ))
  obtain ⟨r,hr,he⟩ := Complex.exists_continuousOn_pow_eq hu isOpen_univ
    (hc.comp ha).continuousOn (by rintro ⟨t,_,h⟩; exact hn _ h) (by decide : 2 ≠ 0)
  have hr' := continuousOn_univ.mp hr
  have he' (t) : r (t + 2*π) ^ 2 = r t ^ 2 := by
    simp only [he,comp_apply,a,Circle.exp_add_two_pi]
  have ha' : Surjective a := by
    intro x
    obtain ⟨t,ht⟩ := Circle.exp_surjective (phase x)
    exact ⟨t,by simp [a,ht,vector_phase]⟩
  have hn' (t) : r t ≠ 0 := fun h => hn (a t) ((he t).symm.trans (by simp [h]))
  rcases root_sign (s := fun t => r (t+2*π)) hr' (hr'.comp (continuous_id.add continuous_const)) hn' he' with h|h
  · obtain ⟨v,hv,hv'⟩ := descend hr' h
    refine Or.inl ⟨v,hv,fun x => ?_⟩
    obtain ⟨t,rfl⟩ := ha' x
    rw [show v (a t) = r t from hv' t]
    exact he t
  · let s (t : ℝ) := r t * (Circle.exp (t/2)).val
    have hs : Continuous s := hr'.mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp (continuous_id.div_const 2)))
    have hp : Periodic s (2*π) := by
      intro t
      simp only [s,half_neg,h t,neg_mul_neg]
    obtain ⟨v,hv,hv'⟩ := descend hs hp
    refine Or.inr ⟨v,hv,fun x => ?_⟩
    obtain ⟨t,rfl⟩ := ha' x
    rw [show v (a t) = s t from hv' t]
    unfold s
    rw [mul_pow,half_sq,he]
    exact congrArg (q (a t) * ·) (unit_vector _).symm


theorem root_smooth {q r : Sphere 1 → ℂ} (hs : Smooth q) (hn : ∀ x, q x ≠ 0)
    (hc : Continuous r) (he : ∀ x, r x ^ 2 = q x) : Smooth r := by
  intro x
  have hne : r x ≠ 0 := fun h => hn _ ((he x).symm.trans (by simp [h]))
  have hq : Smooth (fun x => r x ^ 2) := by simpa only [he] using hs
  let f := fun z : ℂ => z ^ 2
  have hf : ContDiffAt ℝ ∞ f (r x) := contDiffAt_id.pow 2
  obtain ⟨L,hL⟩ := mul_invertible (mul_ne_zero two_ne_zero hne)
  have hd : HasFDerivAt f L.toContinuousLinearMap (r x) := by
    rw [hL]
    have h : HasFDerivAt (id : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) (r x) :=
      hasFDerivAt_id _
    have hm := h.mul h
    rw [show f = (id : ℂ → ℂ) * id from funext fun z => sq z]
    rw [show mul (2 * r x) =
      id (r x) • ContinuousLinearMap.id ℝ ℂ + id (r x) • ContinuousLinearMap.id ℝ ℂ from
      ContinuousLinearMap.ext fun z => by change 2*r x*z = r x*z + r x*z; ring]
    exact hm
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  have hx : r x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hi : ContDiffAt ℝ ∞ e.symm (f (r x)) := hf.to_localInverse hd (by simp)
  have hm : SmoothAt (e.symm ∘ fun z => r z ^ 2) x := hi.contMDiffAt.comp x (hq x)
  exact hm.congr_of_eventuallyEq ((hc.continuousAt.eventually
    (e.open_source.eventually_mem hx)).mono fun _ h => (e.left_inv h).symm)

end TwoLink.External.Spin
