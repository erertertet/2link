module

public import TwoLink.External.ParamStraight

/-!
# A pointed deformation to the identity

When the map is the identity near the pole, the second stage is a
straight line in the complementary stereographic chart.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold Real
open scoped ContDiff Topology Manifold Classical

local instance : Fact (Module.finrank ℝ (E (2+1)) = 2+1) := ⟨finrank_euclideanSpace_fin⟩

variable (q : Sphere 2)

def chart : OpenPartialHomeomorph (Sphere 2) (E 2) := chartAt (E 2) (-q)

lemma source : (chart q).source = {q}ᶜ := by
  change (stereographic' 2 (- -q)).source = _
  rw [stereographic'_source,neg_neg]

lemma target (x : E 2) : x ∈ (chart q).target := by
  change x ∈ (stereographic' 2 (- -q)).target
  rw [stereographic'_target]
  exact mem_univ _

lemma chart_mem {x : Sphere 2} (hx : x ≠ q) : x ∈ (chart q).source := by
  rw [source]
  exact hx

lemma chart_smooth {x : Sphere 2} (hx : x ≠ q) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chart q) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (-q)) (chart_mem q hx)

lemma chart_regular {x : Sphere 2} (hx : x ≠ q) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (chart q) x) :=
  (show OpenPartialHomeomorph.MDifferentiable (𝓡 2) (𝓡 2) (chart q) from
    mdifferentiable_chart _).mfderiv_injective (chart_mem q hx)

lemma chart_inv : ContMDiff (𝓡 2) (𝓡 2) ∞ (chart q).symm := fun x =>
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (-q)) (target q x)

variable (a : Self)

def travel (p : Sphere 2 × ℝ) : Sphere 2 :=
  if p.1 = q then q else (chart q).symm ((1-smoothTransition p.2) • (chart q) (a p.1) +
    smoothTransition p.2 • (chart q) p.1)

lemma travel_fixed (x : Sphere 2) (h : a x = x) (t : ℝ) : travel q a (x,t) = x := by
  by_cases hx : x = q
  · simp [travel,hx]
  unfold travel
  dsimp only
  rw [ite_eq_right hx,h,← add_smul,sub_add_cancel,one_smul,(chart q).left_inv (chart_mem q hx)]

variable {q a} {b c : Self}

lemma travel_near (he : a =ᶠ[𝓝 q] id) (t : ℝ) :
    travel q a =ᶠ[𝓝 (q,t)] Prod.fst := by
  filter_upwards [continuousAt_fst.eventually he] with p hp
  exact travel_fixed q a p.1 hp p.2

def unbend (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ a) (hp : ∀ x, a x = q ↔ x = q)
    (he : a =ᶠ[𝓝 q] id) : Deform q a id where
  f := travel q a
  smooth := by
    rintro ⟨x,t⟩
    by_cases hx : x = q
    · subst x
      exact contMDiffAt_fst.congr_of_eventuallyEq (travel_near he t)
    have ha : a x ≠ q := mt (hp x).mp hx
    have h₁ : ContMDiffAt (M 2) (𝓡 2) ∞ (fun p => chart q (a p.1)) (x,t) :=
      ((chart_smooth q ha).comp x (hs x)).comp (f := Prod.fst) (x,t) contMDiffAt_fst
    have h₂ : ContMDiffAt (M 2) (𝓡 2) ∞ (fun p => chart q p.1) (x,t) :=
      (chart_smooth q hx).comp (x,t) contMDiffAt_fst
    have h₃ : ContMDiffAt (M 2) 𝓘(ℝ,ℝ) ∞ (fun p => smoothTransition p.2) (x,t) :=
      (transition.comp contMDiff_snd) _
    apply ((chart_inv q _).comp (x,t)
      (((contMDiffAt_const (c := (1:ℝ))).sub h₃).smul h₁ |>.add (h₃.smul h₂))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst (isClosed_singleton.isOpen_compl.mem_nhds hx)] with p hp'
    exact ite_eq_right hp'
  first := by
    intro x t ht
    by_cases hx : x = q
    · simp [travel,hx,(hp q).mpr rfl]
    have ha : a x ≠ q := mt (hp x).mp hx
    simp [travel,hx,smoothTransition.zero_of_nonpos ht,(chart q).left_inv (chart_mem q ha)]
  last := by
    intro x t ht
    by_cases hx : x = q
    · simp [travel,hx]
    simp [travel,hx,smoothTransition.one_of_one_le ht,(chart q).left_inv (chart_mem q hx)]
  pole := by
    intro x t
    by_cases hx : x = q
    · simp [travel,hx]
    rw [iff_false_intro hx,iff_false]
    unfold travel
    dsimp only
    rw [ite_eq_right hx]
    have h (v : E 2) : (chart q).symm v ≠ q := by
      have ht := (chart q).map_target (target q v)
      rw [source] at ht
      exact ht
    exact h _
  reg := by
    intro t
    apply regular_id
    filter_upwards [he] with x hx
    exact travel_fixed q a x hx t

end TwoLink.External.Param

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold
open scoped ContDiff Topology Manifold

variable {q : Sphere 2} {a b c : Self}

namespace Deform

variable (A : Deform q a b) (B : Deform q b c)

def join (p : Sphere 2 × ℝ) :=
  if p.2 ≤ 1/2 then A.f (p.1,3*p.2) else B.f (p.1,3*p.2-2)

lemma join_front {p : Sphere 2 × ℝ} (ht : 3*p.2 ≤ 2) :
    A.join B p = A.f (p.1,3*p.2) := by
  unfold join
  split_ifs with h
  · rfl
  rw [A.last _ _ (by linarith),B.first _ _ (by linarith)]

lemma join_back {p : Sphere 2 × ℝ} (ht : 1 ≤ 3*p.2) :
    A.join B p = B.f (p.1,3*p.2-2) := by
  unfold join
  split_ifs with h
  · rw [A.last _ _ ht,B.first _ _ (by linarith)]
  rfl

def trans : Deform q a c where
  f := A.join B
  smooth := by
    intro p
    have hs : ContMDiff (M 2) 𝓘(ℝ,ℝ) ∞ (fun p : Sphere 2 × ℝ => 3*p.2) :=
      (show ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => 3*t) from
        contMDiff_iff_contDiff.mpr (by fun_prop)).comp contMDiff_snd
    rcases lt_or_ge (3*p.2) 2 with h|h
    · apply ((A.smooth.comp (contMDiff_fst.prodMk hs)) p).congr_of_eventuallyEq
      filter_upwards [hs.continuous.continuousAt (gt_mem_nhds h)] with z hz
      exact A.join_front B (le_of_lt hz)
    apply ((B.smooth.comp (contMDiff_fst.prodMk
      (hs.sub (contMDiff_const (c := (2:ℝ)))))) p).congr_of_eventuallyEq
    filter_upwards [hs.continuous.continuousAt (lt_mem_nhds (by linarith : 1 < 3*p.2))] with z hz
    exact A.join_back B (le_of_lt hz)
  first x t ht := (A.join_front B (p := (x,t)) (by dsimp;linarith)).trans
    (A.first _ _ (by dsimp;linarith))
  last x t ht := (A.join_back B (p := (x,t)) (by dsimp;linarith)).trans
    (B.last _ _ (by dsimp;linarith))
  pole x t := by
    by_cases ht : t ≤ 1/2
    · rw [A.join_front B (by dsimp;linarith),A.pole]
    rw [A.join_back B (by dsimp;linarith),B.pole]
  reg t := by
    by_cases ht : t ≤ 1/2
    · rw [show (fun y => A.join B (y,t)) = (fun y => A.f (y,3*t)) from
        funext fun y => A.join_front B (p := (y,t)) (by dsimp;linarith)]
      exact A.reg _
    rw [show (fun y => A.join B (y,t)) = (fun y => B.f (y,3*t-2)) from
      funext fun y => A.join_back B (p := (y,t)) (by dsimp;linarith)]
    exact B.reg _

end Deform

theorem Anchored.pointed {k : Param} (A : Anchored q k) : Nonempty (Deform q k id) := by
  obtain ⟨g,⟨F⟩,he⟩ := A.straight
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ g := by
    exact (F.smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := (1:ℝ))))).congr
      (fun x => (F.last x 1 le_rfl).symm)
  have hp (x) : g x = q ↔ x = q := by rw [← F.last x 1 le_rfl,F.pole]
  exact ⟨F.trans (unbend hs hp he)⟩

end TwoLink.External.Param
