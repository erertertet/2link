module

public import TwoLink.External.CurveSplice
public import TwoLink.External.CurveTwin
import TwoLink.External.RegularInverse

/-!
# A ribbon along an embedded arc, with prescribed ends

Oriented rectangular coordinates patch along the entire interval.
The two outermost joins ensure agreement with the prescribed coordinates
near both endpoints. The map is injective on a uniform rectangular strip.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {γ : ℝ → X} {p : Prop} {O : Orientation X} {a b c L : ℝ}
  {f g : ℝ × ℝ → X}

namespace Axis

def Covered (O : Orientation X) (p : Prop) (γ : ℝ → X) (a b : ℝ) :=
  ∃ f, ∀ t ∈ uIcc a b, Axis O p γ f t

lemma Covered.symm (h : Covered O p γ a b) : Covered O p γ b a := by
  rwa [Covered,uIcc_comm]

lemma Covered.forward (h : Covered O p γ a b) (k : Covered O p γ b c)
    (h₀ : a ≤ c) : Covered O p γ a c := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  rcases le_or_gt b a with h|h
  · exact ⟨g,fun _ ht => hg _ (uIcc_subset_uIcc_right (mem_uIcc_of_le h h₀) ht)⟩
  rcases le_or_gt c b with h'|h'
  · exact ⟨f,fun _ ht => hf _ (uIcc_subset_uIcc_left (mem_uIcc_of_le h₀ h') ht)⟩
  rw [uIcc_of_lt h] at hf
  rw [uIcc_of_lt h'] at hg
  obtain ⟨u,hu,_⟩ := splice h h' hf hg
  exact ⟨u,by rwa [uIcc_of_le h₀]⟩

lemma Covered.trans (h : Covered O p γ a b) (k : Covered O p γ b c) :
    Covered O p γ a c := by
  rcases le_total a c with h'|h'
  · exact h.forward k h'
  exact (k.symm.forward h.symm h').symm

variable [IsManifold (𝓡 2) ∞ X]

lemma full (O : Orientation X) (p : Prop) (hγ : ∀ t, RegularAt γ t) (a b : ℝ) :
    Covered O p γ a b := by
  apply isConnected_univ.isPreconnected.induction₂ (Covered O p γ) _
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) (mem_univ a) (mem_univ b)
  intro x _
  obtain ⟨f,hf⟩ := exists_axis O p hγ x
  obtain ⟨u,v,hx,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf.near
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)] with y hy
  exact ⟨f,fun _ ht => hs (ordConnected_Ioo.uIcc_subset hx hy ht)⟩

theorem ends (hγ : ∀ t, RegularAt γ t) (hL : 0 < L)
    (hf : Axis O p γ f 0) (hg : Axis O p γ g L) :
    ∃ h, (∀ t ∈ Icc 0 L, Axis O p γ h t) ∧
      h =ᶠ[𝓝 (0,0)] f ∧ h =ᶠ[𝓝 (L,0)] g := by
  obtain ⟨u,hu⟩ := full O p hγ 0 L
  rw [uIcc_of_lt hL] at hu
  obtain ⟨l,r,⟨hl,hr⟩,hf'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf.near
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr hL)
  obtain ⟨har,haL⟩ := lt_min_iff.mp ha'
  obtain ⟨v,hv,he,_⟩ := splice ha haL (fun t ht => hf' (Icc_subset_Ioo hl har ht))
    (fun t ht => hu t ⟨ha.le.trans ht.1,ht.2⟩)
  obtain ⟨m,n,⟨hm,hn⟩,hg'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hg.near
  obtain ⟨b,hb,hbL⟩ := exists_between (max_lt hm hL)
  obtain ⟨hmb,hb'⟩ := max_lt_iff.mp hb
  obtain ⟨w,hw,h₁,h₂⟩ := splice hb' hbL (fun t ht => hv t ⟨ht.1,ht.2.trans hbL.le⟩)
    (fun t ht => hg' (Icc_subset_Ioo hmb hn ht))
  exact ⟨w,hw,h₁.trans he,h₂⟩

end Axis

lemma uniform_fibre {Y A : Type} [TopologicalSpace Y] [TopologicalSpace A]
    {K : Set Y} {a : A} {P : Y × A → Prop} (hk : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (y,a), P z) : ∀ᶠ t in 𝓝 a, ∀ y ∈ K, P (y,t) := by
  have hs : K ×ˢ {a} ⊆ interior {z | P z} := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change t = a at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,_,ho,hu,hv,hsub⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior hs
  filter_upwards [ho.mem_nhds (hv (mem_singleton a))] with t ht y hy
  exact interior_subset (hsub (show (y,t) ∈ U ×ˢ V from ⟨hu hy,ht⟩))

lemma small_radius {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, |t| ≤ d → P t := by
  obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨d,hd,fun t ht => hs (by simpa [Metric.mem_closedBall,Real.dist_eq])⟩

namespace Tube

variable {U : Tube X} {x y : Sphere 1} {V : Set X}

structure Ribbon (U : Tube X) (x y : Sphere 1) (γ : ℝ → X) (L w : ℝ)
    (R : ℝ × ℝ → X) : Prop where
  pos : 0 < w
  along : ∀ t ∈ Icc 0 L, R (t,0) = γ t
  chart : ∀ t ∈ Icc 0 L, ∀ v, |v| ≤ w → IsLocalDiffeomorphAt plane (𝓡 2) ∞ R (t,v)
  inj : InjOn R (Icc 0 L ×ˢ Icc (-w) w)
  left : R =ᶠ[𝓝 (0,0)] U.standard x 0
  right : R =ᶠ[𝓝 (L,0)] U.standard y L

theorem Bridge.ribbon [T2Space X] [IsManifold (𝓡 2) ∞ X]
    (h : U.Bridge U x y V L γ) (O : Orientation X) (hU : U.Smooth) :
    ∃ w R, U.Ribbon x y γ L w R := by
  let p := O.pos (U.standard x 0) (0,0)
  have hf : Axis O p γ (U.standard x 0) 0 := by
    refine ⟨standard_local hU _ _ _,?_,Iff.rfl⟩
    filter_upwards [h.left] with t ht
    rw [standard_axis,sub_zero,ht]
  have hg : Axis O p γ (U.standard y L) L := by
    refine ⟨standard_local hU _ _ _,?_,O.standard hU _ _ _⟩
    filter_upwards [h.right] with t ht
    rw [standard_axis,ht]
  obtain ⟨R,hR,hl,hr⟩ := Axis.ends h.regular h.pos hf hg
  let K : Set (ℝ × ℝ) := Icc 0 L ×ˢ {0}
  have hi : InjOn R K := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨c,d⟩ ⟨hc,hd⟩ he
    change b = 0 at hb
    change d = 0 at hd
    subst b d
    exact Prod.ext (h.inj ha hc ((hR a ha).along.self_of_nhds.symm.trans
      (he.trans (hR c hc).along.self_of_nhds))) rfl
  have hD : ∀ z ∈ K, IsLocalDiffeomorphAt plane (𝓡 2) ∞ R z := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change b = 0 at hb
    subst b
    exact (hR a ha).chart
  obtain ⟨W,hw,ho,hj⟩ := RegularLevel.uniform_inj (isCompact_Icc.prod isCompact_singleton)
    hi (fun z hz => (hD z hz).contMDiffAt.continuousAt) (fun z hz => local_inj (hD z hz))
  have hs : ∀ᶠ v in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 L, (t,v) ∈ W ∧
      IsLocalDiffeomorphAt plane (𝓡 2) ∞ R (t,v) :=
    uniform_fibre (P := fun z => z ∈ W ∧ IsLocalDiffeomorphAt plane (𝓡 2) ∞ R z)
      isCompact_Icc (fun t ht =>
        (ho.eventually_mem (hw (show (t,0) ∈ K from ⟨ht,rfl⟩))).and (local_near (hR t ht).chart))
  obtain ⟨w,hp,hs'⟩ := small_radius hs
  refine ⟨w,R,hp,fun t ht => (hR t ht).along.self_of_nhds,
    fun t ht v hv => (hs' v hv t ht).2,hj.mono ?_,hl,hr⟩
  exact fun z hz => (hs' z.2 (abs_le.mpr hz.2) z.1 hz.1).1

end Tube
end TwoLink.External.Curve
