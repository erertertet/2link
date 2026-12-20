module

public import TwoLink.External.MorseTrack

/-!
# Comparing two parametrizations of one regular band

At height t follow a point in the first product and read its
coordinate in the second product. Flatten time at the ends. This
gives a smooth isotopy, including smoothness of its inverse.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Track

open scoped Topology Manifold ContDiff
open Set Function Filter Topology Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    [IsManifold (𝓡 (n+1)) ∞ X] {a b : ℝ} {f : X → ℝ}
    {S T : Type} [TopologicalSpace S] [ChartedSpace (E n) S]
    [TopologicalSpace T] [ChartedSpace (E n) T]
    (G : Track n f S a b) (F : Track n f T a b)

def change (Y : ∀ t ∈ Icc a b, Level n f t) {t : ℝ} (ht : t ∈ Icc a b) :
    S ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ T :=
  (G.face (Y t ht) ht).trans (F.face (Y t ht) ht).symm

lemma change_read (Y : ∀ t ∈ Icc a b, Level n f t) {t : ℝ} (ht : t ∈ Icc a b)
    (w : T) (u : S) : G.change F Y ht u = F.read w (G.go (u,t)) := by
  exact F.face_back (Y t ht) ht w (G.face _ ht u)

lemma change_inverse (Y : ∀ t ∈ Icc a b, Level n f t) {t : ℝ} (ht : t ∈ Icc a b) :
    (G.change F Y ht).symm = F.change G Y ht := rfl

lemma change_smooth (Y : ∀ t ∈ Icc a b, Level n f t) {τ : ℝ → ℝ} (hs : ContDiff ℝ ∞ τ)
    (ht : ∀ t, τ t ∈ Icc a b) :
    ContMDiff (timeModel n) (𝓡 n) ∞
      (fun z : S × ℝ => G.change F Y (ht z.2) z.1) := by
  intro z
  let k (p : S × ℝ) := (p.1,τ p.2)
  have hk : ContMDiff (timeModel n) (timeModel n) ∞ k :=
    contMDiff_fst.prodMk (hs.contMDiff.comp contMDiff_snd)
  have hg := (G.localD (k z) (ht _)).contMDiffAt.comp z (hk z)
  have hm : ∀ᶠ p in 𝓝 z, f ((G.go ∘ k) p) ∈ Icc a b :=
    Eventually.of_forall fun p => by
      change f (G.go (p.1,τ p.2)) ∈ Icc a b
      rw [G.height _ (ht _)]
      exact ht _
  let w := G.change F Y (ht z.2) z.1
  apply (F.read_smooth w hg hm).congr_of_eventuallyEq
  exact Eventually.of_forall fun p => G.change_read F Y (ht p.2) w p.1

variable {A : Level n f a} {B : Level n f b} {L : EndShift (n+1) f a}
  {R : EndShift (n+1) f b} (P : Passage A B L R)

theorem compare (hr : ∀ x, f x ∈ Icc a b → ¬Critical (n+1) f x) :
    ∃ Q : Passage A B L R, ∀ u,
      Q.e (G.face A (left_mem_Icc.mpr P.ab.le) u) = G.face B (right_mem_Icc.mpr P.ab.le) u := by
  let Y : ∀ t ∈ Icc a b, Level n f t :=
    fun _ ht => ⟨A.smooth,fun x hx => hr x (hx.symm ▸ ht)⟩
  obtain ⟨w,hw,_,hw',h₀,h₁⟩ := ramp (show (0:ℝ) < 1 by norm_num)
  let τ := fun t => a+(b-a)*w t
  have hs : ContDiff ℝ ∞ τ := contDiff_const.add (contDiff_const.mul hw)
  have ht (t : ℝ) : τ t ∈ Icc a b := by
    unfold τ
    have h := P.ab
    constructor <;> nlinarith [(hw' t).1,(hw' t).2]
  have e₀ : τ 0 = a := by simp [τ,(h₀ 0 le_rfl).self_of_nhds]
  have e₁ : τ 1 = b := by simp [τ,(h₁ 1 le_rfl).self_of_nhds]
  let e := G.face A (left_mem_Icc.mpr P.ab.le)
  let I : Passage.Motion A := fun t => e.symm.trans (G.change P.track Y (ht t))
  have hi : ∀ u, I 0 u = u := by
    intro u
    have he (t : ℝ) (h : t ∈ Icc a b) (ha : t = a) : G.change P.track Y h (e.symm u) = u := by
      subst t
      apply (P.track.face A h).injective
      exact ((P.track.face A h).apply_symm_apply (e (e.symm u))).trans
        ((e.apply_symm_apply u).trans (P.track_low u).symm)
    exact he _ (ht 0) e₀
  have hsm : Passage.SmoothMotion I := fun z _ =>
    (G.change_smooth P.track Y hs ht _).comp z
      ((e.symm.contMDiff_toFun _).prodMap' contMDiffAt_id)
  have hrev : Passage.SmoothReverse I := fun z _ =>
    (e.contMDiff_toFun _).comp z (P.track.change_smooth G Y hs ht z)
  obtain ⟨Q,hQ⟩ := P.twisted I hi hsm hrev
  refine ⟨Q,fun u => ?_⟩
  have he (t : ℝ) (h : t ∈ Icc a b) (hb : t = b) :
      P.e (G.change P.track Y h (e.symm (e u))) = G.face B (right_mem_Icc.mpr P.ab.le) u := by
    subst t
    rw [e.symm_apply_apply,← P.track_high]
    exact (P.track.face B h).apply_symm_apply _
  rw [hQ]
  exact he _ (ht 1) e₁

theorem passage [T2Space X] [SecondCountableTopology X] (A : Level n f a) (B : Level n f b)
    (L : EndShift (n+1) f a) (R : EndShift (n+1) f b) (hab : a < b)
    (hk : IsCompact (f ⁻¹' Icc a b)) (hr : ∀ x, f x ∈ Icc a b → ¬Critical (n+1) f x) :
    ∃ Q : Passage A B L R, ∀ u,
      Q.e (G.face A (left_mem_Icc.mpr hab.le) u) = G.face B (right_mem_Icc.mpr hab.le) u := by
  obtain ⟨P⟩ := Passage.exists_passage A B L R hab hk hr
  exact G.compare P hr

end TwoLink.External.Morse.Track
