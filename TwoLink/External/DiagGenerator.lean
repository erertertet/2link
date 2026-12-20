module

public import TwoLink.External.DiagCharts

/-!
# Restricting diagonal generators

A tiny normal sphere in a smaller chart can be chosen in the coordinates
of a larger chart. The radial projection for the larger chart is a left
inverse. This makes the integral index for the larger chart surjective
even on cycles supported in the smaller chart square.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X]

theorem diagonal_vanish [T2Space X] [ChartedSpace Model X] {n : ℕ} (hn : n < 5) :
    Vanish n (off X) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have low : Lower n (off X) := by
      cases n with
      | zero => trivial
      | succ n => exact ih n (by omega) (by omega)
    apply vanish_of_local low
    rintro ⟨x,y⟩ U hu hx
    by_cases e : x = y
    · subst y
      obtain ⟨c,hc,hs⟩ := Chart.small_square (hu.mem_nhds hx)
      exact ⟨_,c.square_open,⟨hc,hc⟩,hs,local_vanish hn c.projection⟩
    · refine ⟨_,hu.inter isClosed_diagonal.isOpen_compl,⟨hx,e⟩,inter_subset_left,?_⟩
      intro z hz
      exact bounds_off hz.1 (Inside.mono hz.1 inter_subset_right)

namespace Chart

variable {c b : Chart X}

theorem square_mono (h : b.U ⊆ c.U) : b.sq ⊆ c.sq := Set.prod_mono h h

def incl (h : b.U ⊆ c.U) : C(b.punctured,c.punctured) :=
  .inclusion (inter_subset_inter_left (off X) (square_mono h))

theorem small_section (h : b.U ⊆ c.U) :
    ∃ s : C(Sphere 4,b.punctured),
      c.projection.toFun.comp ((incl h).comp s) = .id (Sphere 4) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty b.U)
  let p : c.U := ⟨x.val,h x.property⟩
  let f (u : Model) := (c.e.symm (u + c.e p)).val
  have hf : Continuous f :=
    (c.e.symm.continuous.comp (continuous_id.add continuous_const)).subtypeVal
  have hz : f 0 ∈ b.U := by
    simp only [f,zero_add,Homeomorph.symm_apply_apply]
    exact x.property
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((b.isOpen.preimage hf).mem_nhds hz)
  let r : Set.Ioi (0:ℝ) := ⟨ε/2,half_pos hε⟩
  let v (s : Sphere 4) := (homeomorphUnitSphereProd Model).symm (s,r)
  have hv : Continuous v :=
    (homeomorphUnitSphereProd Model).symm.continuous.comp (continuous_id.prodMk continuous_const)
  let w (s : Sphere 4) := c.difference.symm (p,v s)
  have hw : Continuous w := c.difference.symm.continuous.comp (continuous_const.prodMk hv)
  have hb (s : Sphere 4) : (w s).val ∈ b.punctured := by
    refine ⟨⟨x.property,?_⟩,(w s).property.2⟩
    change f (v s).val ∈ b.U
    apply he
    rw [Metric.mem_ball,dist_zero_right]
    have hv' : (v s).val = (ε/2) • s.val :=
      homeomorphUnitSphereProd_symm_apply_coe Model (s,r)
    rw [hv',norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hε),
      mem_sphere_zero_iff_norm.mp s.property,mul_one]
    exact half_lt_self hε
  let s : C(Sphere 4,b.punctured) := ⟨fun t => ⟨(w t).val,hb t⟩,hw.subtypeVal.subtype_mk hb⟩
  refine ⟨s,ContinuousMap.ext fun t => ?_⟩
  change ((homeomorphUnitSphereProd Model) (c.difference (w t)).2).1 = t
  simp only [w,Homeomorph.apply_symm_apply,v]

def number (c : Chart X) := index c.projection

lemma number_zero (z : cycles 5 (off X) c.sq) :
    c.number z = 0 ↔ z.val ∈ bounds 5 (off X) c.sq := index_zero c.projection z

lemma number_small (h : b.U ⊆ c.U) (k : ℤ) :
    ∃ z : cycles 5 (off X) b.sq, c.number ⟨z.val,cycles_mono (square_mono h) z.property⟩ = k := by
  obtain ⟨s,hs⟩ := small_section h
  obtain ⟨y,rfl⟩ := (sphereTop 3).surjective k
  obtain ⟨z,hz⟩ := boundaryClass_surjective (O := off X) (U := b.sq)
    (Ambient.push 4 s y)
  refine ⟨z,?_⟩
  change sphereTop 3 (Ambient.push 4 c.projection.toFun
    (boundaryClass 4 (off X) c.sq _)) = _
  rw [boundaryClass_natural (square_mono h),hz]
  change sphereTop 3 (Ambient.push 4 c.projection.toFun
    (Ambient.push 4 (incl h) (Ambient.push 4 s y))) = _
  rw [← Ambient.push_comp 4 s,← Ambient.push_comp,hs,Ambient.push_id]

end Chart
end TwoLink.External.Diag
