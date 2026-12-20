module

public import TwoLink.External.HigherHurPrism
public import TwoLink.External.HigherHurCycle

/-!
# Compatible homotopies of singular simplices

A motion assigns a homotopy to each simplex, starting at that simplex.
The tracks agree whenever faces agree. An extension in the next
dimension is obtained by gluing the tracks on the sides of a prism
and including the original simplex on its bottom, followed by the
prism retraction. We choose the stationary extension on every simplex
whose boundary is already constant.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Singular Hur Prism
open Convexity (StdSimplex)
local notation "I" => unitInterval

variable {X : Type} [TopologicalSpace X] {n : ℕ} {y : X}

def Coherent : {n : ℕ} → (Simplex n X → C(P n,X)) → Prop
  | 0,_ => True
  | n+1,H => ∀ (σ τ : Simplex (n+1) X) (i j : Fin (n+2)), face σ i = face τ j →
      ∀ (t : I) (x : Delta n), H σ (t,incl i x) = H τ (t,incl j x)

structure Motion (n : ℕ) (y : X) where
  run : Simplex n X → C(P n,X)
  start : ∀ σ x, run σ (0,x) = σ x
  fixed : ∀ p, run (ContinuousMap.const _ y) p = y
  coherent : Coherent run

namespace Motion

variable (H : Motion n y)

def stop (σ : Simplex n X) : Simplex n X :=
  ⟨fun x => H.run σ (1,x),(H.run σ).continuous.comp
    (continuous_const.prodMk continuous_id)⟩

def track (σ : Simplex n X) : ContinuousMap.Homotopy σ (H.stop σ) :=
  ⟨H.run σ,H.start σ,fun _ => rfl⟩

def Done : Prop := ∀ σ x, H.run σ (1,x) = y

theorem agree (σ : Simplex (n+1) X) {i j : Fin (n+2)}
    (t : I) (x : Delta (n+1)) (hi : x.weights i = 0) (hj : x.weights j = 0) :
    H.run (face σ i) (t,dropVertex i x) = H.run (face σ j) (t,dropVertex j x) := by
  by_cases h : j = i
  · rw [h]
  obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq h
  obtain ⟨w,rfl⟩ := (incl_zero_iff i x).mp hi
  rw [incl_weight] at hj
  cases n with
  | zero =>
    have he : (∑ k, w.weights k) = 1 := by simp
    have hz (k) : w.weights k = 0 := by rw [show k = p from by omega]; exact hj
    simp [hz] at he
  | succ n =>
    obtain ⟨z,rfl⟩ := (incl_zero_iff p w).mp hj
    rw [dropVertex_incl,← incl_incl,dropVertex_incl]
    exact (H.coherent _ _ _ _ (face_face σ i p) t z).symm

theorem extension (σ : Simplex (n+1) X) :
    ∃ F : C(P (n+1),X), (∀ x, F (0,x) = σ x) ∧
      (∀ t i z, F (t,incl i z) = H.run (face σ i) (t,z)) ∧
      (∀ a : Based n y, σ = a.simplex → ∀ p, F p = σ p.2) := by
  classical
  by_cases h : ∃ a : Based n y, σ = a.simplex
  · obtain ⟨a,rfl⟩ := h
    refine ⟨⟨fun p => a.simplex p.2,a.simplex.continuous.comp continuous_snd⟩,fun _ => rfl,
      fun t i z => ?_,fun _ _ _ => rfl⟩
    rw [a.on_face,H.fixed]
    exact DFunLike.congr_fun (a.on_face i) z
  let R := retract (n := n+1)
  let S : Option (Fin (n+2)) → Set (P (n+1))
    | none => {p | (R p).1 = 0}
    | some i => {p | (R p).2.weights i = 0}
  have hc (p) : ∃ i, p ∈ S i := by
    rcases hits p with h₀|⟨i,hi⟩
    · exact ⟨none,h₀⟩
    · exact ⟨some i,hi⟩
  let g : Option (Fin (n+2)) → P (n+1) → X
    | none => fun p => σ (R p).2
    | some i => fun p => H.run (face σ i) ((R p).1,dropVertex i (R p).2)
  have hb (p) (i) (ht : (R p).1 = 0) (hi : (R p).2.weights i = 0) :
      g (some i) p = g none p := by
    simp only [g,ht,H.start,face_apply,incl_dropVertex i hi]
  have hg {p i j} (hi : p ∈ S i) (hj : p ∈ S j) : g i p = g j p := by
    cases i <;> cases j
    · rfl
    · exact (hb _ _ hi hj).symm
    · exact hb _ _ hj hi
    · exact H.agree σ _ _ hi hj
  let f (p) := g (hc p).choose p
  have he (i) {p} (hi : p ∈ S i) : f p = g i p := hg (hc p).choose_spec hi
  have hf : Continuous f := by
    refine (locallyFinite_of_finite S).continuous
      (Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr (hc p)) (fun i => ?_) (fun i => ?_)
    · cases i with
      | none => exact isClosed_eq R.continuous.fst continuous_const
      | some i =>
        exact isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i).comp
          R.continuous.snd) continuous_const
    · have hgi : Continuous (g i) := by
        cases i with
        | none => exact σ.continuous.comp R.continuous.snd
        | some i =>
          exact (H.run (face σ i)).continuous.comp
            (R.continuous.fst.prodMk ((dropVertex i).continuous.comp R.continuous.snd))
      exact hgi.continuousOn.congr fun _ hp => he i hp
  refine ⟨⟨f,hf⟩,fun x => ?_,fun t i z => ?_,fun a e => (h ⟨a,e⟩).elim⟩
  · change f (0,x) = _
    rw [he none (show (R (0,x)).1 = 0 from congrArg Prod.fst (bottom x))]
    simp only [g,R,bottom]
  · change f (t,incl i z) = _
    have hi : (t,incl i z) ∈ S (some i) := by
      change (retract (t,incl i z)).2.weights i = 0
      rw [side]
      exact incl_zero i z
    rw [he (some i) hi]
    simp only [g,R,side,dropVertex_incl]


def raise : Motion (n+1) y where
  run σ := (H.extension σ).choose
  start σ := (H.extension σ).choose_spec.1
  fixed p := (H.extension _).choose_spec.2.2 0 rfl p
  coherent := by
    intro σ τ i j he t x
    rw [(H.extension σ).choose_spec.2.1 t i x,(H.extension τ).choose_spec.2.1 t j x,he]

theorem raised_face (σ : Simplex (n+1) X) (t : I) (i) (x) :
    H.raise.run σ (t,incl i x) = H.run (face σ i) (t,x) :=
  (H.extension σ).choose_spec.2.1 t i x

theorem stop_face (σ : Simplex (n+1) X) (i) :
    face (H.raise.stop σ) i = H.stop (face σ i) :=
  ContinuousMap.ext fun x => H.raised_face σ 1 i x

def normalized (h : H.Done) (σ : Simplex (n+1) X) : Based n y :=
  ⟨H.raise.stop σ,fun i => (H.stop_face σ i).trans (ContinuousMap.ext (h _))⟩

def normalization (h : H.Done) : Normalization n y where
  normalize := H.normalized h
  fixed a := Based.ext (ContinuousMap.ext fun x =>
    (H.extension _).choose_spec.2.2 a rfl (1,x))
  compatible σ := ⟨H.raise.raise.stop σ,H.raise.stop_face σ⟩

end Motion
end TwoLink.External.HigherHur
