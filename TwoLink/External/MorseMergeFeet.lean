module

public import TwoLink.External.MorseMergeCritical
public import TwoLink.External.MorseHandleCut

/-!
# The two descending directions at first contact

The negative part of a Morse chart retracts onto its descending sphere.
Both sides of a first contact must meet this sphere, forcing index one.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Merge.Sides

open scoped Topology ContDiff Manifold
open Function Set Metric Filter Manifold Hyperbola

variable {X : Type} [TopologicalSpace X] {V : Set X} {f : X → ℝ} {y : X}
  {n : ℕ} [ChartedSpace (E n) X] {d : ℝ}

lemma box {k l : ℕ} (hd : 0 < d) {u : E k} {v : E l}
    (hv : ‖v‖ < ‖u‖) (hu : ‖u‖ ≤ Real.sqrt d) :
    (u,v) ∈ block k l d ∧ height (u,v) < 0 := by
  have h₁ := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv
  have h₂ := ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hu).trans_eq
    (Real.sq_sqrt hd.le)
  refine ⟨⟨?_,?_⟩,sub_neg.mpr h₁⟩
  · rw [abs_le]
    simp only [height]
    constructor <;> linarith [sq_nonneg ‖v‖]
  change ‖u‖^2 * ‖v‖^2 ≤ d^2
  rw [sq d]
  exact mul_le_mul h₂ (h₁.le.trans h₂) (sq_nonneg _) hd.le

lemma along (H : Sides f V y) (N : Normal n f y) (hd : N.Fits d)
    {T : Type} [TopologicalSpace T] {S : Set T} (hs : IsPreconnected S)
    (p : T → ModelSpace n N.index) (hp : Continuous p)
    (hv : ∀ z ∈ S, ‖(p z).2‖ < ‖(p z).1‖) (hu : ∀ z ∈ S, ‖(p z).1‖ ≤ Real.sqrt d)
    {a b : T} (ha : a ∈ S) (hb : b ∈ S) :
    N.e.symm (p a) ∈ V ↔ N.e.symm (p b) ∈ V := by
  have ht : MapsTo p S N.e.target :=
    fun z hz => hd.2 (box hd.1 (hv z hz) (hu z hz)).1
  have hc : ContinuousOn (N.e.symm ∘ p) S :=
    N.e.symm.contMDiffOn_toFun.continuousOn.comp hp.continuousOn ht
  refine H.reaches (hs.image _ hc) ?_ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (N.inv_height (ht hz)).trans_lt (add_lt_of_neg_right _
    (box hd.1 (hv z hz) (hu z hz)).2)

lemma descend (H : Sides f V y) (N : Normal n f y) (hd : N.Fits d)
    (u : E N.index) (v : E (n-N.index))
    (hv : ‖v‖ < ‖u‖) (hu : ‖u‖ ≤ Real.sqrt d) :
    ∃ w : E N.index, ‖w‖ = 1 ∧
      (N.e.symm (u,v) ∈ V ↔ N.e.symm (Real.sqrt d • w,0) ∈ V) := by
  have hpos := (norm_nonneg v).trans_lt hv
  let w := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  have h₁ := H.along N hd (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    (fun t : ℝ => (u,t • v)) (by fun_prop)
    (fun t ht => by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv)
    (fun _ _ => hu) (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have he (t : ℝ) (ht : t ∈ Icc ‖u‖ (Real.sqrt d)) : ‖t • w‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos.le.trans ht.1),hw,mul_one]
  have h₂ := H.along N hd isPreconnected_Icc
    (fun t : ℝ => (t • w,0)) (by fun_prop)
    (fun t ht => by
      simp only [norm_zero,he t ht]
      exact hpos.trans_le ht.1)
    (fun t ht => (he t ht).le.trans ht.2)
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
  rw [one_smul,zero_smul] at h₁
  have he' : ‖u‖ • w = u := smul_inv_smul₀ hpos.ne' u
  rw [he'] at h₂
  exact ⟨w,hw,h₁.trans h₂⟩


lemma near (H : Sides f V y) (N : Normal n f y) (hd : N.Fits d) :
    ∀ᶠ z in 𝓝 y, z ∈ below f (f y) →
      ∃ w : E N.index, ‖w‖ = 1 ∧ (z ∈ V ↔ N.e.symm (Real.sqrt d • w,0) ∈ V) := by
  have he : ‖(N.e y).1‖ < Real.sqrt d := by
    rw [N.zero,Prod.fst_zero,norm_zero]
    exact Real.sqrt_pos.mpr hd.1
  have hc : ContinuousAt (fun z => ‖(N.e z).1‖) y :=
    (N.e.toOpenPartialHomeomorph.continuousAt N.mem).fst.norm
  filter_upwards [N.e.open_source.mem_nhds N.mem,hc.eventually (gt_mem_nhds he)] with z hz hu hl
  have hv : ‖(N.e z).2‖ < ‖(N.e z).1‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← sub_neg]
    exact (N.chart_height hz).trans_lt (sub_neg.mpr hl)
  have h := H.descend N hd _ _ hv hu.le
  rw [Prod.mk.eta,show N.e.symm (N.e z) = z from N.e.left_inv hz] at h
  exact h

lemma two_feet (H : Sides f V y) (N : Normal n f y) (hd : N.Fits d) :
    ∃ u v : E N.index, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      N.e.symm (Real.sqrt d • u,0) ∈ V ∧ N.e.symm (Real.sqrt d • v,0) ∉ V := by
  obtain ⟨W,hW,ho,hy⟩ := mem_nhds_iff.mp (H.near N hd)
  obtain ⟨a,ha,hv⟩ := mem_closure_iff.mp H.touchLeft W ho hy
  obtain ⟨b,hb,hu,hn⟩ := mem_closure_iff.mp H.touchRight W ho hy
  obtain ⟨u,h₁,he⟩ := hW ha (H.sub hv)
  obtain ⟨v,h₂,he'⟩ := hW hb hu
  exact ⟨u,v,h₁,h₂,he.mp hv,mt he'.mpr hn⟩

lemma index_one (H : Sides f V y) (N : Normal n f y) : N.index = 1 := by
  obtain ⟨d,_,hd⟩ := N.small_fits zero_lt_one
  obtain ⟨u,v,hu,hv,hl,hr⟩ := H.two_feet N hd
  have h₀ : N.index ≠ 0 := by
    intro h
    have : ∀ x : E N.index, x = 0 := by rw [h]; exact fun _ => Subsingleton.elim _ _
    simp [this] at hu
  by_contra hn
  have hi : 1 < Module.rank ℝ (E N.index) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < N.index by omega)
  have hi' := isPreconnected_sphere hi 0 1
  have hnorm (z : E N.index) (hz : z ∈ sphere 0 1) : ‖Real.sqrt d • z‖ = Real.sqrt d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      show ‖z‖ = 1 by simpa using hz,mul_one]
  apply hr
  exact (H.along N hd hi' (fun z => (Real.sqrt d • z,0)) (by fun_prop)
    (fun z hz => by simp only [norm_zero,hnorm z hz]; exact Real.sqrt_pos.mpr hd.1)
    (fun z hz => (hnorm z hz).le) (a := u) (b := v) (by simpa using hu)
    (by simpa using hv)).mp hl

end TwoLink.External.Morse.Merge.Sides
