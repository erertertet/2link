module

public import TwoLink.External.EngulfThin
public import TwoLink.External.SardAt
public import TwoLink.External.SardFiber

/-!
# Moving two-dimensional sets across a compact diagram

The incidence equation between a translated five-dimensional diagram
and a fixed surface has a seven-dimensional parameter space and five
equations. For almost every translation the regular fibers admit finite
smooth two-dimensional parameterizations. Two translated surfaces miss
one another for almost every translation by the same argument in
dimension four.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Engulf

open scoped ContDiff Manifold
open Function Set Metric MeasureTheory Manifold

variable {A B : Set (E 5)} {D : Set (E 5 × E 5)}

local instance : MeasurableSpace (E 5) := borel _
local instance : BorelSpace (E 5) := ⟨rfl⟩

private lemma ae_miss (ha : Thin A) (hb : Thin B) :
    ∀ᵐ p : E 5 ∂Measure.addHaar, Disjoint ((fun x => p + x) '' A) B := by
  obtain ⟨ι,_,a,K,hA,rfl⟩ := ha
  obtain ⟨κ,_,b,L,hB,rfl⟩ := hb
  let f (i : ι) (j : κ) (z : E 2 × E 2) := b j z.2 - a i z.1
  have hf (i : ι) (j : κ) (z : E 2 × E 2) (hz : z ∈ K i ×ˢ L j) :
      ContDiffAt ℝ ∞ (f i j) z :=
    ((contMDiffAt_iff_contDiffAt.mp ((hB j).2 _ hz.2)).comp z contDiffAt_snd).sub
      ((contMDiffAt_iff_contDiffAt.mp ((hA i).2 _ hz.1)).comp z contDiffAt_fst)
  have h : ∀ᵐ p : E 5 ∂Measure.addHaar, ∀ i j, Sard.Regular (f i j) (K i ×ˢ L j) p :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Sard.ae_regular_at _ (hf i j)
  filter_upwards [h] with p hp
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ hy
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,v,hv,he⟩ := mem_iUnion.mp hy
  have hr := hp i j (u,v) ⟨hu,hv⟩ (show b j v - a i u = p by rw [he,add_sub_cancel_right])
  have hd := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (f i j) (u,v)).toLinearMap) hr
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at hd
  omega

def incidence (p : E 5) (D : Set (E 5 × E 5)) (B : Set (E 5)) : Set (E 5) :=
  {x | ∃ u v, (u,v) ∈ D ∧ p + v ∈ B ∧ x = p + u}

lemma thin_level {K : Set (E 5 × E 2)} {f g : E 5 × E 2 → E 5} {p : E 5}
    (hk : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z)
    (hg : ∀ z ∈ K, ContDiffAt ℝ ∞ g z) (hp : Sard.Regular f K p) :
    Thin (g '' {z ∈ K | f z = p}) := by
  have hd : Module.finrank ℝ (E 5 × E 2) = Module.finrank ℝ (E 5) + Module.finrank ℝ (E 2) :=
    Module.finrank_prod
  obtain ⟨ι,_,q,L,hq,he⟩ := Sard.finite_charts (E 2) hd hk hf hp
  rw [he,image_iUnion]
  apply Thin.iUnion
  intro i
  rw [image_image]
  apply Thin.piece _ (hq i).1
  intro z hz
  have hm : q i z ∈ {z ∈ K | f z = p} := he.symm ▸
    mem_iUnion.mpr (show ∃ j, q i z ∈ q j '' L j from ⟨i,z,hz,rfl⟩)
  exact ((hg _ hm.1).comp z ((hq i).2 z hz)).contMDiffAt

private lemma ae_incidence (hd : Diagram D) (hb : Thin B) :
    ∀ᵐ p : E 5 ∂Measure.addHaar, Thin (incidence p D B) := by
  obtain ⟨ι,_,d,K,hD,rfl⟩ := hd
  obtain ⟨κ,_,b,L,hB,rfl⟩ := hb
  let f (i : ι) (j : κ) (z : E 5 × E 2) := b j z.2 - (d i z.1).2
  let g (p : E 5) (i : ι) (z : E 5 × E 2) := p + (d i z.1).1
  have hf (i : ι) (j : κ) (z : E 5 × E 2) (hz : z ∈ K i ×ˢ L j) :
      ContDiffAt ℝ ∞ (f i j) z :=
    ((contMDiffAt_iff_contDiffAt.mp ((hB j).2 _ hz.2)).comp z contDiffAt_snd).sub
      (((hD i).2 _ hz.1).comp z contDiffAt_fst).snd
  have h : ∀ᵐ p : E 5 ∂Measure.addHaar, ∀ i j, Sard.Regular (f i j) (K i ×ˢ L j) p :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Sard.ae_regular_at _ (hf i j)
  filter_upwards [h] with p hp
  have he : incidence p (⋃ i, d i '' K i) (⋃ j, b j '' L j) =
      ⋃ i, ⋃ j, g p i '' {z ∈ K i ×ˢ L j | f i j z = p} := by
    ext x
    constructor
    · rintro ⟨u,v,hd,hb,rfl⟩
      obtain ⟨i,s,hs,hds⟩ := mem_iUnion.mp hd
      obtain ⟨j,t,ht,hbt⟩ := mem_iUnion.mp hb
      refine mem_iUnion₂.mpr ⟨i,j,(s,t),⟨⟨hs,ht⟩,?_⟩,?_⟩
      · simp [f,hds,hbt]
      simp [g,hds]
    · intro hx
      obtain ⟨i,j,z,⟨hz,hf⟩,rfl⟩ := mem_iUnion₂.mp hx
      refine ⟨(d i z.1).1,(d i z.1).2,mem_iUnion.mpr ⟨i,z.1,hz.1,rfl⟩,
        mem_iUnion.mpr ⟨j,z.2,hz.2,sub_eq_iff_eq_add.mp hf⟩,rfl⟩
  rw [he]
  refine Thin.iUnion fun i => Thin.iUnion fun j =>
    thin_level ((hD i).1.prod (hB j).1) (hf i j) ?_ (hp i j)
  intro z hz
  exact contDiffAt_const.add (((hD i).2 _ hz.1).comp z contDiffAt_fst).fst

lemma small_translation (ha : Thin A) (hb : Thin B) (hd : Diagram D) {r : ℝ} (hr : 0 < r) :
    ∃ p : E 5, ‖p‖ < r ∧ Disjoint ((fun x => p + x) '' A) B ∧ Thin (incidence p D B) := by
  obtain ⟨p,hp,h⟩ := (Sard.dense_of_ae ((ae_miss ha hb).and (ae_incidence hd hb))).inter_open_nonempty
    (ball 0 r) isOpen_ball ⟨0,mem_ball_self hr⟩
  exact ⟨p,mem_ball_zero_iff.mp hp,h⟩

end TwoLink.External.Engulf
