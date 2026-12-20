module

public import TwoLink.External.HigherHurCone

/-!
# Hurewicz injectivity for constant-boundary simplices

For a simply connected target, vanishing homology in the intervening
degrees produces coherent contractions in lower dimensions. Therefore
in the first possibly nonzero degree, any constant-boundary simplex
representing zero is null homotopic relative to its boundary.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Singular Ambient Prism
local notation "I" => unitInterval

variable {X : Type} [TopologicalSpace X] {n : ℕ} {y : X}

lemma Based.stationary (a : Based n y) (h : a.Relative) :
    ∃ F : ContinuousMap.Homotopy a.simplex (.const _ y),
      (∀ t (i : Fin (n+2)) x, F (t,incl i x) = y) ∧ (a = 0 → ∀ p, F p = y) := by
  by_cases he : a = 0
  · subst a
    exact ⟨ContinuousMap.Homotopy.refl (ContinuousMap.const _ y),fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  · obtain ⟨F,hF⟩ := h
    exact ⟨F,hF,fun e => (he e).elim⟩

namespace Motion

theorem vertices [PathConnectedSpace X] (y : X) : ∃ M : Motion 0 y, M.Done := by
  have hr (x : X) : ∃ p : Path x y, x = y → ∀ t, p t = y := by
    by_cases h : x = y
    · subst x
      exact ⟨Path.refl y,fun _ _ => rfl⟩
    · exact ⟨PathConnectedSpace.somePath x y,fun e => (h e).elim⟩
  choose r h using hr
  let x : Delta 0 := .single 0
  let M : Motion 0 y := {
    run := fun σ => ⟨fun p => r (σ x) p.1,(r _).continuous.comp continuous_fst⟩
    start := fun σ z => (r _).source.trans (congrArg σ (Subsingleton.elim x z))
    fixed := fun _ => h _ rfl _
    coherent := trivial }
  exact ⟨M,fun σ _ => (r (σ x)).target⟩

theorem next (M : Motion n y) (h : M.Done) (null : ∀ a : Based n y, a.Relative) :
    ∃ N : Motion (n+1) y, N.Done := by
  choose F hf hg using fun a => Based.stationary a (null a)
  let G (σ : Simplex (n+1) X) : ContinuousMap.Homotopy (M.raise.stop σ) (.const _ y) :=
    F (M.normalized h σ)
  let K (σ : Simplex (n+1) X) : ContinuousMap.Homotopy σ (.const _ y) :=
    (M.raise.track σ).trans (G σ)
  have fixed (p) : K (ContinuousMap.const _ y) p = y := by
    have h₀ : M.normalized h (ContinuousMap.const _ y) = 0 := (M.normalization h).fixed 0
    unfold K
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact M.raise.fixed _
    · exact hg _ h₀ _
  have coherent : Coherent (n := n+1) (fun σ => (K σ).toContinuousMap) := by
    intro σ τ i j he t x
    change K σ (t,incl i x) = K τ (t,incl j x)
    unfold K
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    split
    · exact M.raise.coherent σ τ i j he _ x
    · exact (hf _ _ i x).trans (hf _ _ j x).symm
  let N : Motion (n+1) y := {
    run := fun σ => (K σ).toContinuousMap
    start := fun σ => (K σ).apply_zero
    fixed := fixed
    coherent := coherent }
  exact ⟨N,fun σ => (K σ).apply_one⟩

end Motion

variable [SimplyConnectedSpace X]

/-- All homology groups from degree 2 through n vanish. -/
def Vanish (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ k : ℕ, k+2 ≤ n → Subsingleton (H (k+2) X)

theorem contractions (y : X) (h : Vanish X n) : ∃ M : Motion n y, M.Done := by
  induction n with
  | zero => exact Motion.vertices y
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih (fun k hk => h k (by omega))
    apply M.next hM
    cases n with
    | zero => exact fun a => a.edge_caps.relative
    | succ n =>
      have := h n le_rfl
      exact fun a => (a.caps_of_zero (M.normalization hM) (Subsingleton.elim _ _)).relative

theorem Based.relative_of_zero (a : Based (n+1) y)
    (h : Vanish X (n+1)) (ha : a.cls = 0) : a.Relative := by
  obtain ⟨M,hM⟩ := contractions y h
  exact (a.caps_of_zero (M.normalization hM) ha).relative

end TwoLink.External.HigherHur
