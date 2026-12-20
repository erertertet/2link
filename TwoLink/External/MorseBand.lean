module

public import TwoLink.External.TrackMotion
public import TwoLink.External.NormalTransfer
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Height-preserving identifications on bands

A partial diffeomorphism identifies *entire* level sets for the
values in a given set. Its source and target may be larger. Both
regular tracks and prescribed critical charts can be transported.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped Topology Manifold ContDiff
open Set Function Filter Topology Manifold

structure Band (n : ℕ) {X Y : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    [TopologicalSpace Y] [ChartedSpace (E (n+1)) Y]
    (f : X → ℝ) (g : Y → ℝ) (U : Set ℝ) where
  e : PartialDiffeomorph (𝓡 (n+1)) (𝓡 (n+1)) X Y ∞
  source : ∀ x, f x ∈ U → x ∈ e.source
  target : ∀ y, g y ∈ U → y ∈ e.target
  value : ∀ x ∈ e.source, g (e x) = f x

namespace Band

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    [TopologicalSpace Y] [ChartedSpace (E (n+1)) Y]
    {a b t : ℝ} {f : X → ℝ} {g : Y → ℝ} {U : Set ℝ}
    (D : Band n f g U)

lemma back {y : Y} (hy : y ∈ D.e.target) : f (D.e.symm y) = g y := by
  have h := D.value _ (D.e.map_target hy)
  erw [D.e.right_inv hy] at h
  exact h.symm

def symm : Band n g f U where
  e := D.e.symm
  source := D.target
  target := D.source
  value _ h := D.back h

lemma direct {x : X} (hx : x ∈ D.e.source) :
    IsLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ D.e x :=
  D.e.isLocalDiffeomorphAt _ _ _ hx

lemma germ {x : X} (hx : x ∈ D.e.source) : g ∘ D.e =ᶠ[𝓝 x] f :=
  (D.e.open_source.eventually_mem hx).mono D.value

lemma critical (hg : Smooth (n+1) g) {x : X} (hx : x ∈ D.e.source) :
    Critical (n+1) g (D.e x) ↔ Critical (n+1) f x :=
  critical_pull (D.direct hx) (D.germ hx) hg

lemma reverse_critical (hg : Smooth (n+1) g) {y : Y} (hy : y ∈ D.e.target) :
    Critical (n+1) f (D.e.symm y) ↔ Critical (n+1) g y := by
  have h := D.critical hg (D.e.map_target hy)
  erw [D.e.right_inv hy] at h
  exact h.symm

include D in
lemma regular (hg : Smooth (n+1) g) {V : Set ℝ} (hs : V ⊆ U)
    (hr : ∀ x, f x ∈ V → ¬Critical (n+1) f x) :
    ∀ y, g y ∈ V → ¬Critical (n+1) g y := by
  intro y hy h
  have ht := D.target y (hs hy)
  exact hr _ (by rwa [D.back ht]) ((D.reverse_critical hg ht).mpr h)

include D in
lemma level (hg : Smooth (n+1) g) (ht : t ∈ U) (A : Level n f t) : Level n g t :=
  ⟨hg,D.regular hg (singleton_subset_iff.mpr ht) A.regular⟩

def track {S : Type} [TopologicalSpace S] [ChartedSpace (E n) S]
    (G : Track n f S a b) (hs : Icc a b ⊆ U) : Track n g S a b where
  go := D.e ∘ G.go
  localD q h := (G.localD _ h).comp _ _ (D.direct (D.source _ (hs (by rwa [G.height _ h]))))
  value q h := by
    have hx := D.source (G.go q) (hs (by rwa [G.height _ h]))
    filter_upwards [(G.localD _ h).contMDiffAt.continuousAt.eventually (D.germ hx),
      G.value _ h] with p hp hq
    exact hp.trans hq
  inj t ht u v he := by
    have hx (w : S) := D.source (G.go (w,t)) (hs (by rwa [G.height _ ht]))
    exact G.inj _ ht (D.e.toPartialEquiv.injOn (hx u) (hx v) he)
  full y hy := by
    have ht := D.target y (hs hy)
    obtain ⟨u,hu⟩ := G.full (D.e.symm y) (by rwa [D.back ht])
    rw [D.back ht] at hu
    exact ⟨u,(congrArg D.e hu).trans (D.e.right_inv ht)⟩

variable [IsManifold (𝓡 (n+1)) ∞ X] [IsManifold (𝓡 (n+1)) ∞ Y]

def face (A : Level n f t) (B : Level n g t) (ht : t ∈ U) :
    A.Space ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ B.Space where
  toFun u := B.point (D.e (A.incl u)) ((D.value _ (D.source _ (by rwa [A.height]))).trans
    (A.height u))
  invFun v := A.point (D.e.symm (B.incl v)) ((D.back (D.target _ (by rwa [B.height]))).trans
    (B.height v))
  left_inv u := A.injective (D.e.left_inv (D.source _ (by rwa [A.height])))
  right_inv v := B.injective (D.e.right_inv (D.target _ (by rwa [B.height])))
  contMDiff_toFun u := by
    apply B.lift_smooth
    change ContMDiffAt (𝓡 n) (𝓡 (n+1)) ∞ (D.e ∘ A.incl) u
    exact (D.direct (D.source _ (by rwa [A.height]))).contMDiffAt.comp u (A.incl_smooth u)
  contMDiff_invFun v := by
    apply A.lift_smooth
    change ContMDiffAt (𝓡 n) (𝓡 (n+1)) ∞ (D.e.symm ∘ B.incl) v
    exact (D.symm.direct (D.target (B.incl v) (by rwa [B.height]))).contMDiffAt.comp v
      (B.incl_smooth v)

lemma face_incl (A : Level n f t) (B : Level n g t) (ht : t ∈ U) (u : A.Space) :
    B.incl (D.face A B ht u) = D.e (A.incl u) := rfl

end Band
end TwoLink.External.Morse
