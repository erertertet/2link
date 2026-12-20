module

public import TwoLink.External.FibreMarked
public import TwoLink.External.FibreStep

/-!
# Reducing a family to balls up to boundary parametrizations

Both possible choices of the framing in a surgery step can be
handled by the same induction. In the end the original exterior
marking gives sliceness for the parametrizations obtained by the flow.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open Set Function Ambient Filter Metric Manifold Topology
open scoped Topology Manifold ContDiff

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

namespace State

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}

namespace Sheet

variable {B : FibreBody} (A : S.Sheet i B)

lemma loose_rim (T : B.LooseBall) : ∀ᶠ r in 𝓝 (1:ℝ), r ≤ 1 → ∀ x : Sphere 2,
    A.e (T.f (r • x.val)) = S.V.incoming.c (L.component i (T.h x),1-r) := by
  have ht : Tendsto (fun r : ℝ => 1-r) (𝓝 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 1-r) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := 1)).tendsto
  filter_upwards [T.rim,ht.eventually A.rim] with r hr hr' h x
  rw [hr h,hr']

end Sheet

variable (S)

theorem loose {B : Fin m → FibreBody} (A : ∀ i, S.Sheet i (B i)) (T : ∀ i, (B i).LooseBall) :
    Nonempty (InitialFilling (changeParam L fun i => (T i).h)) := by
  let f (i : Fin m) := (A i).e ∘ (T i).f
  have he (i) : f i '' closedBall 0 1 = S.V.region ∩ S.fibre i := by
    rw [show f i = (A i).e ∘ (T i).f from rfl,image_comp,(T i).image,(A i).image]
  have hc : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i, r ≤ 1 → ∀ x : Sphere 2,
      f i (r • x.val) = S.V.incoming.c (L.component i ((T i).h x),1-r) :=
    eventually_all.mpr fun i => (A i).loose_rim (T i)
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp hc
  let a := max (1/2) (1-d/2)
  have ha : 0 < a := lt_max_of_lt_left (by norm_num)
  have hb : a < 1 := max_lt (by norm_num) (by linarith)
  have h₀ (i) (x : E 3) (hx : x ∈ closedBall 0 1) :=
    ((A i).smooth _ ((T i).into hx)).self_of_nhds
  apply S.finish_changed (changeParam_carrier L (fun i => (T i).h))
    (⟨f,?_,?_,?_,?_,?_,?_,?_⟩ : S.V.Filling (fromSphere (changeParam L fun i => (T i).h)))
  · exact fun i => (he i).ge
  · exact fun i x hx => (h₀ i x hx).comp x ((T i).smooth x hx)
  · intro i x hx
    rw [show f i = (A i).e ∘ (T i).f from rfl,mfderiv_comp x
      ((h₀ i x hx).mdifferentiableAt (by simp))
      (((T i).smooth x hx).mdifferentiableAt (by simp))]
    exact ((A i).immersion _ ((T i).into hx)).comp ((T i).immersion x hx)
  · exact fun i => (A i).inj.comp (T i).inj (T i).into
  · intro i j hij
    rw [he,he]
    exact (S.disjoint hij).mono inter_subset_right inter_subset_right
  · exact fun i => mapsTo_iff_image_subset.mpr ((he i).le.trans inter_subset_left)
  · exact fun i => (A i).interior.comp (T i).interior
  refine ⟨a,ha,hb,?_⟩
  intro i x r hr
  have h : 1-d/2 ≤ r := (le_max_right _ _).trans hr.1
  have hn : r ∈ ball (1:ℝ) d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hr.2]
  exact hδ hn i hr.2 x

end State

namespace Family

variable {m : ℕ} {L : TwoLink m} {M : Trace L} (F : Family M) (i : Fin m)

def Resolves : Prop := ∃ G : Family M, Nonempty (G.B i).LooseBall ∧ F.SameAway i G

lemma resolved (h : Nonempty (F.B i).LooseBall) : F.Resolves i := ⟨F,h,fun _ _ => rfl⟩

lemma resolve_back {G : Family M} (he : F.SameAway i G) (h : G.Resolves i) : F.Resolves i := by
  obtain ⟨T,ht,ha⟩ := h
  exact ⟨T,ht,fun j hj => (ha j hj).trans (he j hj)⟩

lemma resolve_at (P : (F.B i).Site) (ha : (F.A i).Admissible P)
    (h : ∀ G : Family M, G.B i = P.result → G.Resolves i) : F.Resolves i := by
  obtain ⟨G,he,hg⟩ := F.realize i P ha
  exact F.resolve_back i hg (h G he)

lemma resolve_either (P : (F.B i).Site)
    (h₀ : ∀ G : Family M, G.B i = P.result → G.Resolves i)
    (h₁ : ∀ G : Family M, G.B i = P.twisted.result → G.Resolves i) :
    F.Resolves i := by
  obtain ⟨G,he,hg⟩ := F.surgery i P
  exact F.resolve_back i hg (he.elim (h₀ G) (h₁ G))

theorem resolve_finite (h : ∀ (G : Family M) (j : Fin m), PathConnectedSpace (G.B j).K →
      G.Resolves j) (J : Finset (Fin m)) (hc : ∀ j ∈ J, PathConnectedSpace (F.B j).K) :
    ∃ G : Family M, (∀ j ∈ J, Nonempty (G.B j).LooseBall) ∧ ∀ j ∉ J, G.B j = F.B j := by
  induction J using Finset.induction_on generalizing F with
  | empty => exact ⟨F,by simp,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨G,hj',hg⟩ := h F j (hc _ (Finset.mem_insert_self _ _))
    have hk : ∀ k ∈ J, PathConnectedSpace (G.B k).K := by
      intro k hk
      have hn : k ≠ j := by rintro rfl; exact hj hk
      rw [hg k hn]
      exact hc k (Finset.mem_insert_of_mem hk)
    obtain ⟨T,ht,he⟩ := ih G hk
    refine ⟨T,?_,?_⟩
    · intro k hk'
      rcases Finset.mem_insert.mp hk' with rfl|hm
      · rw [he _ hj];exact hj'
      exact ht k hm
    intro k hk'
    have hn := not_or.mp (mt Finset.mem_insert.mpr hk')
    exact (he k hn.2).trans (hg k hn.1)


theorem slice_changed (hc : F.AllConnected)
    (h : ∀ (G : Family M) (j : Fin m), PathConnectedSpace (G.B j).K → G.Resolves j)
    (hm : 2 ≤ m) : ∃ u, SmoothlySlice (changeParam L u) := by
  obtain ⟨G,hg,_⟩ := F.resolve_finite h Finset.univ (fun j _ => hc j)
  obtain ⟨v⟩ := G.S.loose G.A fun j => (hg j (Finset.mem_univ _)).some
  exact ⟨_,v.smoothlySlice hm⟩

end Family
end TwoLink.External.Meridian.Trace
