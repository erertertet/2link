module

public import TwoLink.External.CurveAngle

/-!
# Descending two overlapping real strips to an embedded annulus

The coordinate at the seam uses a signed parameter. The other strip
uses parameters strictly between the two ends of the period.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {b : Sphere 1} {L e : ℝ} {C R : ℝ × ℝ → X}

def seam (e : ℝ) := {z : ℝ × ℝ | |z.1| < 2*e}

def neck (L e : ℝ) := {z : ℝ × ℝ | e < z.1 ∧ z.1 < L-e}

lemma cover_eq {z y : ℝ × ℝ} (hL : 0 < L) :
    cover b L z = cover b L y ↔ z.2 = y.2 ∧ ∃ n : ℤ, z.1 = y.1 + n*L := by
  rw [cover,cover,Prod.mk.injEq,and_comm,rotate_eq_iff]
  exact and_congr_right' (exists_congr (fun n => by
    rw [div_eq_iff hL.ne',add_mul,div_mul_cancel₀ _ hL.ne']))

lemma cover_inj {A : Set (ℝ × ℝ)} (hL : 0 < L)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x.1 < y.1 + L) : InjOn (cover b L) A := by
  intro x hx y hy h
  rw [cover,cover,Prod.mk.injEq] at h
  have hlt {u v : ℝ} (h : u < v + L) : u/L < v/L+1 :=
    (div_lt_iff₀ hL).mpr (by rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul];exact h)
  exact Prod.ext ((div_left_inj₀ hL.ne').mp
    (rotate_inj (hlt (ha x hx y hy)) (hlt (ha y hy x hx)) h.1)) h.2

lemma cover_cross {z y : ℝ × ℝ} (he : 0 < e) (hs : 4*e < L)
    (hz : z ∈ seam e) (hy : y ∈ neck L e) :
    cover b L z = cover b L y ↔ z.2 = y.2 ∧ (y.1 = z.1 ∨ y.1 = L + z.1) := by
  have hL : 0 < L := by linarith
  rw [cover_eq hL,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨n,hn⟩
    change |z.1| < 2*e at hz
    obtain ⟨hl,hr⟩ := abs_lt.mp hz
    rcases hy with ⟨hu,hv⟩
    have hi : (n:ℝ) < 1 := by
      apply (mul_lt_mul_iff_left₀ hL).mp
      linarith
    have hj : (-2:ℝ) < n := by
      apply (mul_lt_mul_iff_left₀ hL).mp
      linarith
    norm_cast at hi hj
    rcases (show n = 0 ∨ n = -1 by omega) with rfl|rfl
    · left;simpa using hn.symm
    · right;norm_num at hn;linarith
  · rintro (h|h)
    · exact ⟨0,by simpa using h.symm⟩
    exact ⟨-1,by norm_num;linarith⟩

lemma strips_cover (b : Sphere 1) (he : 0 < e) (hs : 4*e < L)
    (x : Sphere 1 × ℝ) : ∃ z, (z ∈ seam e ∨ z ∈ neck L e) ∧ cover b L z = x := by
  have hL : 0 < L := by linarith
  obtain ⟨r,⟨h₁,h₂⟩,hr⟩ := rotate_rep b x.1
  have hp : cover b L (r*L,x.2) = x := Prod.ext (by
    simp [cover,mul_div_cancel_right₀ _ hL.ne',hr]) rfl
  have hl := mul_nonneg h₁ hL.le
  have hu : r*L < L := mul_lt_of_lt_one_left hL h₂
  by_cases ht : r*L < 2*e
  · exact ⟨_,Or.inl (show (r*L,x.2) ∈ seam e from by
      change |r*L| < 2*e; rwa [abs_of_nonneg hl]),hp⟩
  by_cases ht' : r*L < L-e
  · exact ⟨_,Or.inr (show (r*L,x.2) ∈ neck L e from ⟨by dsimp;linarith,ht'⟩),hp⟩
  refine ⟨(r*L-L,x.2),Or.inl ?_,?_⟩
  · change |r*L-L| < 2*e;rw [abs_lt];constructor <;> linarith
  · refine Eq.trans ?_ hp
    rw [cover_eq hL]
    exact ⟨rfl,-1,by dsimp;norm_num;ring⟩

structure Strips (b : Sphere 1) (L e : ℝ) (C R : ℝ × ℝ → X) : Prop where
  pos : 0 < e
  short : 4*e < L
  central : ∀ z ∈ seam e, IsLocalDiffeomorphAt plane (𝓡 2) ∞ C z
  side : ∀ z ∈ neck L e, IsLocalDiffeomorphAt plane (𝓡 2) ∞ R z
  cent_inj : InjOn C (seam e)
  side_inj : InjOn R (neck L e)
  meet : ∀ z ∈ seam e, ∀ y ∈ neck L e, cover b L z = cover b L y ↔ C z = R y

namespace Strips

variable (h : Strips b L e C R)
include h

lemma long : 0 < L := by linarith [h.pos,h.short]

lemma seam_inj : InjOn (cover b L) (seam e) := by
  apply cover_inj h.long
  intro x hx y hy
  change |x.1| < 2*e at hx
  change |y.1| < 2*e at hy
  linarith [(abs_lt.mp hx).2,(abs_lt.mp hy).1,h.short]

lemma neck_inj : InjOn (cover b L) (neck L e) := by
  apply cover_inj h.long
  intro x hx y hy
  linarith [hx.2,hy.1,h.pos]


omit h in
def rel (C R : ℝ × ℝ → X) (e : ℝ) (z : ℝ × ℝ) (p : X) : Prop :=
  z ∈ seam e ∧ C z = p ∨ z ∈ neck L e ∧ R z = p

lemma rel_iff {z y : ℝ × ℝ} {p q : X} (hz : rel (L := L) C R e z p)
    (hy : rel (L := L) C R e y q) :
    cover b L z = cover b L y ↔ p = q := by
  rcases hz with ⟨hz,rfl⟩|⟨hz,rfl⟩ <;> rcases hy with ⟨hy,rfl⟩|⟨hy,rfl⟩
  · exact ⟨fun h' => congrArg C (h.seam_inj hz hy h'),
      fun h' => congrArg _ (h.cent_inj hz hy h')⟩
  · exact h.meet z hz y hy
  · exact (eq_comm.trans (h.meet y hy z hz)).trans eq_comm
  · exact ⟨fun h' => congrArg R (h.neck_inj hz hy h'),
      fun h' => congrArg _ (h.side_inj hz hy h')⟩

lemma total (x : Sphere 1 × ℝ) :
    ∃ p z, rel (L := L) C R e z p ∧ cover b L z = x := by
  obtain ⟨z,hz,he⟩ := strips_cover b h.pos h.short x
  rcases hz with h|h
  · exact ⟨_,z,Or.inl ⟨h,rfl⟩,he⟩
  exact ⟨_,z,Or.inr ⟨h,rfl⟩,he⟩

omit h in
lemma descend {b : Sphere 1} {L : ℝ} (hL : 0 < L)
    {F : Sphere 1 × ℝ → X} {z : ℝ × ℝ} {G : ℝ × ℝ → X}
    (he : F ∘ cover b L =ᶠ[𝓝 z] G) (hg : IsLocalDiffeomorphAt plane (𝓡 2) ∞ G z) :
    IsLocalDiffeomorphAt Tube.model (𝓡 2) ∞ F (cover b L z) := by
  have hc := cover_local b hL z
  have hd := (change_of_local hc).symm
  have hi := local_of_change hd
  have hh : IsLocalDiffeomorphAt plane (𝓡 2) ∞ G (hc.localInverse (cover b L z)) := by
    rw [hd.at_point];exact hg
  apply local_congr (hi.comp _ _ hh)
  filter_upwards [hd.left,hd.tends.eventually he] with y hy hy'
  exact (congrArg F hy.symm).trans hy'

theorem annulus : ∃ Z : Tube X, Z.Smooth ∧
    (∀ z ∈ seam e, Z.map (cover b L z) = C z) ∧
    (∀ z ∈ neck L e, Z.map (cover b L z) = R z) := by
  choose F A hA hF using h.total
  have hi : Injective F := by
    intro x y h'
    exact (hF x).symm.trans (((h.rel_iff (hA x) (hA y)).mpr h').trans (hF y))
  have h₁ (z) (hz : z ∈ seam e) : F (cover b L z) = C z :=
    (h.rel_iff (hA _) (Or.inl ⟨hz,rfl⟩)).mp (hF _)
  have h₂ (z) (hz : z ∈ neck L e) : F (cover b L z) = R z :=
    (h.rel_iff (hA _) (Or.inr ⟨hz,rfl⟩)).mp (hF _)
  have hs : IsLocalDiffeomorph Tube.model (𝓡 2) ∞ F := by
    intro x
    obtain ⟨z,hz,rfl⟩ := strips_cover b h.pos h.short x
    rcases hz with hz|hz
    · apply descend h.long _ (h.central z hz)
      have ho : IsOpen (seam e) := isOpen_lt continuous_fst.abs continuous_const
      filter_upwards [ho.mem_nhds hz] with u hu
      exact h₁ u hu
    · apply descend h.long _ (h.side z hz)
      have ho : IsOpen (neck L e) :=
        (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
      filter_upwards [ho.mem_nhds hz] with u hu
      exact h₂ u hu
  exact ⟨⟨F,IsOpenEmbedding.of_continuous_injective_isOpenMap hs.contMDiff.continuous hi hs.isOpenMap⟩,hs,h₁,h₂⟩

end Strips
end TwoLink.External.Curve
