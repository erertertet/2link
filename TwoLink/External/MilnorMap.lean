module

public import TwoLink.External.MilnorRows

/-!
# A classifying map realizing a prescribed homomorphism

In a local gauge the active labels are locally constant. At a zero of
the weight, the norm of every coordinate is bounded by the absolute
value of the weight. This proves continuity including at chart boundaries.
On the interval a global gauge exists, so lifted endpoints compute the
induced homomorphism on fundamental groups.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor.Rows

open Set Filter Topology
open scoped unitInterval Classical

variable {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group P]
  {T : VK.Transport X P} (R : Rows T)

def pull (f : C(Y,X)) : Rows (T.pull f) where
  w n := (R.w n).comp f
  label n := R.label n ∘ f
  cover y := R.cover (f y)
  parallel n _ _ p hp := R.parallel n (p.map f.continuous) hp

theorem point_pull (f : C(Y,X)) (y : Y) : (R.pull f).point y = R.point (f y) := rfl

section

variable [LocallyPathConnectedSpace X]

lemma cont_gauge {x : X} {U : Set X} (hu : U ∈ 𝓝 x) (l : X → P)
    (hl : ∀ {a b : X} (p : Path a b), range p ⊆ U → l b * T.val p = l a) :
    ContinuousAt (fun y => l y • R.point y) x := by
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  refine continuousAt_pi.mpr fun n => continuousAt_pi.mpr fun g => ?_
  change ContinuousAt (fun y => (l y • R.point y).val n g) x
  simp only [R.coord]
  have hw := (R.w n).continuous.continuousAt (x := x)
  by_cases hx : R.w n x = 0
  · rw [ContinuousAt]
    simp only [hx,ite_self]
    apply squeeze_zero_norm (a := fun y => ‖R.w n y‖)
    · intro y
      split <;> simp
    simpa [hx] using hw.norm.tendsto
  obtain ⟨V,hv,h⟩ := LocalCochain.local_join
    (inter_mem hu ((isOpen_ne_fun (R.w n).continuous continuous_const).mem_nhds hx))
  have hconst : ∀ᶠ y in 𝓝 x, l y * R.label n y = l x * R.label n x := by
    filter_upwards [hv] with y hy
    obtain ⟨p,hp⟩ := h _ (mem_of_mem_nhds hv) _ hy
    rw [R.parallel n p (fun t => (hp ⟨t,rfl⟩).2),← mul_assoc,hl p (hp.trans inter_subset_left)]
  by_cases he : l x * R.label n x = g
  · apply hw.congr
    filter_upwards [hconst] with y hy
    simp [hy,he]
  apply (show ContinuousAt (fun _ : X => (0:ℝ)) x from continuousAt_const).congr
  filter_upwards [hconst] with y hy
  simp [hy,he]

def classify : C(X,Base P) := by
  refine ⟨fun x => proj (R.point x),continuous_iff_continuousAt.mpr fun x => ?_⟩
  obtain ⟨n,hn⟩ := R.cover x
  have hc := R.cont_gauge ((isOpen_ne_fun (R.w n).continuous continuous_const).mem_nhds hn)
    (fun y => (R.label n y)⁻¹) (by
      intro a b p hp
      rw [R.parallel n p fun t => hp ⟨t,rfl⟩,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one])
  exact (proj.continuous.continuousAt.comp hc).congr
    (Eventually.of_forall fun y => proj_smul _ _)

theorem classify_apply (x : X) : R.classify x = proj (R.point x) := rfl

theorem lift_loop {x : X} (p : Path x x) :
    ∃ z : C(I,Total P), proj ∘ z = p.map R.classify.continuous ∧
      z 0 = R.point x ∧ z 1 = (T.val p)⁻¹ • R.point x := by
  let S := T.pull p.toContinuousMap
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,(0:I).property⟩
  obtain ⟨l,hl⟩ := labels S (U := univ) (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let f (t : I) := l 0 * (l t)⁻¹
  let B := R.pull p.toContinuousMap
  let z : C(I,Total P) :=
    ⟨fun t => f t • B.point t,continuous_iff_continuousAt.mpr fun _ =>
      B.cont_gauge univ_mem f (by
        intro a b q hq
        change f b * S.val q = f a
        simp only [f,hl q hq,mul_inv_rev]
        group)⟩
  refine ⟨z,funext (fun t => proj_smul _ _),?_,?_⟩
  · change (l 0 * (l 0)⁻¹) • R.point (p 0) = _
    rw [mul_inv_cancel,one_smul,p.source]
  let idPath : Path (0:I) 1 := ⟨.id _,rfl,rfl⟩
  have hv : S.val idPath = T.val p := T.curve_path p
  change (l 0 * (l 1)⁻¹) • R.point (p 1) = _
  rw [hl idPath (subset_univ _),hv,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul,p.target]

theorem classify_map (x : X) (g : FundamentalGroup X x) :
    group (R.point x) (FundamentalGroup.map R.classify x g) = T.representation x g := by
  change group (R.point x) (FundamentalGroup.fromPath (g.toPath.map R.classify)) =
    T.classVal g.toPath
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [← hp,← Path.Homotopic.Quotient.mk_map]
  obtain ⟨z,h,h₀,h₁⟩ := R.lift_loop p
  exact (group_lift _ h h₀ h₁).trans (inv_inv _)

end
end TwoLink.External.Milnor.Rows
