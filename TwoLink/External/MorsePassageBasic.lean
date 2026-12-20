module

public import TwoLink.External.MorsePassage

/-!
# Existence of a passage with prescribed end coordinates
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Filter Function Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  [IsManifold (𝓡 (n+1)) ∞ X] {f : X → ℝ} {a b c : ℝ}
  {A : Level n f a} {B : Level n f b} {C : Level n f c}
  {L : EndShift (n+1) f a} {R : EndShift (n+1) f b} {S : EndShift (n+1) f c}

namespace Collared

variable (Q : Collared L R) (A : Level n f a) (B : Level n f b)

def coordinates (q : A.Space × ℝ) : X × ℝ := (A.incl q.1,q.2-a)

lemma coordinates_smooth : ContMDiff (timeModel n) (timeModel (n+1)) ∞ (coordinates A) :=
  (A.incl_smooth.comp contMDiff_fst).prodMk (contMDiff_snd.sub contMDiff_const)

def send := Q.go ∘ coordinates A
def retr (y : X) := Q.back (y,f y-a)

lemma send_valid (u : A.Space) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᶠ q in 𝓝 (u,t), ContMDiffAt (timeModel n) (𝓡 (n+1)) ∞ (Q.send A) q ∧
      f (Q.send A q) = q.2 ∧ Q.retr (Q.send A q) = A.incl q.1 := by
  have hv : Valid (n+1) f 1 Q.go Q.back (coordinates A (u,t)) :=
    Q.forward _ (A.height u) _ ⟨sub_nonneg.mpr ht.1,sub_le_sub ht.2 le_rfl⟩
  filter_upwards [(coordinates_smooth A).continuous.continuousAt.eventually hv] with q hq
  have he : f (Q.send A q) = q.2 := by
    rw [send,comp_apply,hq.2.1]
    simp only [coordinates,A.height,one_mul,add_sub_cancel]
  exact ⟨hq.1.comp q (coordinates_smooth A q),he,by rw [retr,he]; exact hq.2.2⟩

omit [IsManifold (𝓡 (n+1)) ∞ X] in
lemma retr_valid {y : X} (hy : f y ∈ Icc a b) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ Q.retr z ∧
      ∃ u : A.Space, Q.retr z = A.incl u ∧ Q.send A (u,f z) = z := by
  have hv := Q.reverse y (f y-a) ⟨sub_nonneg.mpr hy.1,sub_le_sub hy.2 le_rfl⟩
    (add_sub_cancel _ _).symm
  have hs : ContMDiff (𝓡 (n+1)) (timeModel (n+1)) ∞ (fun z => (z,f z-a)) :=
    contMDiff_id.prodMk (A.smooth.sub contMDiff_const)
  filter_upwards [hs.continuous.continuousAt.eventually hv] with z hz
  have he : f (Q.retr z) = a := by
    rw [retr,hz.2.1]
    ring
  exact ⟨hz.1.comp z (hs z),A.point _ he,rfl,hz.2.2⟩

def endMap (h : a < b) (u : A.Space) : B.Space :=
  B.point _ (Q.send_valid A u (right_mem_Icc.mpr h.le)).self_of_nhds.2.1

def startMap (h : a < b) (v : B.Space) : A.Space :=
  ((Q.retr_valid A (y := B.incl v) (by rw [B.height]; exact right_mem_Icc.mpr h.le)
    ).self_of_nhds.2).choose

omit [IsManifold (𝓡 (n+1)) ∞ X] in
lemma startMap_eq (h : a < b) (v : B.Space) :
    Q.retr (B.incl v) = A.incl (Q.startMap A B h v) ∧
      Q.send A (Q.startMap A B h v,b) = B.incl v := by
  have he := ((Q.retr_valid A (y := B.incl v)
    (by rw [B.height]; exact right_mem_Icc.mpr h.le)).self_of_nhds.2).choose_spec
  exact ⟨he.1,(congrArg (fun t => Q.send A (Q.startMap A B h v,t))
    (B.height v).symm).trans he.2⟩

def transport (h : a < b) : A.Space ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ B.Space where
  toFun := Q.endMap A B h
  invFun := Q.startMap A B h
  left_inv u := A.injective ((Q.startMap_eq A B h _).1.symm.trans
    (Q.send_valid A u (right_mem_Icc.mpr h.le)).self_of_nhds.2.2)
  right_inv v := B.injective (Q.startMap_eq A B h v).2
  contMDiff_toFun u := by
    apply B.lift_smooth
    exact ((Q.send_valid A u (right_mem_Icc.mpr h.le)).self_of_nhds.1).comp u
      (f := fun w => (w,b)) (contMDiffAt_id.prodMk contMDiffAt_const)
  contMDiff_invFun v := by
    apply A.lift_smooth
    have he := (Q.retr_valid A (y := B.incl v) (by rw [B.height]; exact right_mem_Icc.mpr h.le)
      ).self_of_nhds.1
    exact (he.comp v (B.incl_smooth v)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (Q.startMap_eq A B h w).1.symm)

def passage (h : a < b) : Passage A B L R where
  ab := h
  e := Q.transport A B h
  go := Q.send A
  back := Q.retr
  forward u _ ht := Q.send_valid A u ht
  reverse _ hy := Q.retr_valid A hy
  start u := by
    have hc := (coordinates_smooth A).continuous.tendsto (u,a)
    rw [show coordinates A (u,a) = (A.incl u,0) from Prod.ext rfl (sub_self _)] at hc
    exact (hc.eventually (Q.start _ (A.height u))).mono fun q hq => hq (A.height q.1)
  finish u := ((coordinates_smooth A).continuous.continuousAt.eventually
    (Q.finish _ (A.height u))).mono fun q hq => by
      have he := hq (A.height q.1)
      rw [coordinates] at he
      simp only [sub_sub_sub_cancel_right] at he
      exact he

end Collared

theorem Passage.exists_passage [T2Space X] [SecondCountableTopology X]
    (A : Level n f a) (B : Level n f b)
    (L : EndShift (n+1) f a) (R : EndShift (n+1) f b)
    (h : a < b) (hk : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ z, f z ∈ Icc a b → ¬ Critical (n+1) f z) : Nonempty (Passage A B L R) := by
  obtain ⟨Q⟩ := collared_band L R A.smooth h hk hr
  exact ⟨Q.passage A B h⟩

end TwoLink.External.Morse
