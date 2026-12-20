module

public import TwoLink.External.ConnectComponents
public import TwoLink.External.SardManifold

/-!
# The exterior of the regular levels is path connected

A line through a specified exterior point meets the level only
when its second point lies in a cone of measure zero. Two lines
suffice to join any two exterior points.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open scoped Topology ContDiff unitInterval Manifold
open Function Set Filter Metric MeasureTheory Manifold

namespace Connect

theorem image_null {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ A < Module.finrank ℝ B) {f : A → B} {G : Set A}
    (hf : ∀ x ∈ G, ContDiffAt ℝ ∞ f x) :
    μ (f '' G) = 0 := by
  refine measure_mono_null ?_ (Sard.critical_values_null_at μ hf)
  apply image_mono
  intro x hx
  refine ⟨hx,?_⟩
  intro hs
  exact hd.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ f x).toLinearMap) hs)

def cone (P : RegularLevel (E 5) (E 2) (E 3)) (a : E 5) (q : P.Space × ℝ) : E 5 :=
  a + q.2 • (q.1.val - a)

theorem cone_null (P : RegularLevel (E 5) (E 2) (E 3)) (a : E 5) :
    volume (range (cone P a)) = 0 := by
  let V (p : P.Space) := (chartAt (E 3) p).source
  have hn (x : P.Space) (_ : x ∈ (univ : Set P.Space)) : V x ∈ 𝓝[univ] x :=
    mem_nhdsWithin_of_mem_nhds ((chartAt (E 3) x).open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨T,_,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin hn
  let G (p : P.Space) (u : E 3 × ℝ) := a + u.2 • ((P.incl ∘ (chartAt (E 3) p).symm) u.1 - a)
  let D (p : P.Space) := (chartAt (E 3) p).target ×ˢ (univ : Set ℝ)
  refine measure_mono_null (t := ⋃ p ∈ T, G p '' D p) ?_ ?_
  · rintro _ ⟨⟨x,t⟩,rfl⟩
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    let c := chartAt (E 3) p
    refine mem_iUnion₂.mpr ⟨p,hp,(c x,t),⟨c.map_source hx,mem_univ _⟩,?_⟩
    change a + t • (P.incl (c.symm (c x)) - a) = _
    rw [c.left_inv hx]
    rfl
  refine (measure_biUnion_null_iff hc).mpr fun p _ => image_null volume ?_ ?_
  · simp [Module.finrank_prod,E]
  intro u hu
  have hf : ContDiffOn ℝ ∞ (P.incl ∘ (chartAt (E 3) p).symm) (chartAt (E 3) p).target :=
    contMDiffOn_iff_contDiffOn.mp (P.incl_smooth.comp_contMDiffOn contMDiffOn_chart_symm)
  have hh := hf.contDiffAt ((chartAt (E 3) p).open_target.mem_nhds hu.1)
  exact contDiffAt_const.add (contDiffAt_snd.smul ((hh.comp u contDiffAt_fst).sub contDiffAt_const))

end Connect

namespace Trace

variable {m : ℕ} {L : TwoLink m} (M : Trace L)

theorem ae_line (x : M.Exterior) :
    ∀ᵐ z : E 5, ∀ t : ℝ, x.val + t • (z - x.val) ∈ (⋃ i, (M.P i).locus)ᶜ := by
  have ha : ∀ᵐ z : E 5, ∀ i, z ∉ range (Connect.cone (M.P i) x.val) := by
    refine ae_all_iff.mpr fun i => ?_
    simpa only [ae_iff,not_not,ofPred_mem_eq] using Connect.cone_null (M.P i) x.val
  filter_upwards [ha] with z hz t h
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul,add_zero] at h
    exact x.property h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  apply hz i
  refine ⟨(⟨_,hi⟩,t⁻¹),?_⟩
  simp [Connect.cone,inv_smul_smul₀ ht]

theorem exterior_connected : PathConnectedSpace M.Exterior := by
  refine ⟨⟨M.inclusion M.x⟩,fun x y => ?_⟩
  obtain ⟨z,hx,hy⟩ := ((M.ae_line x).and (M.ae_line y)).exists
  have hz : z ∈ (⋃ i, (M.P i).locus)ᶜ := by simpa using hx 1
  have hj (a : M.Exterior) (ha : ∀ t : ℝ, a.val + t • (z - a.val) ∈ (⋃ i, (M.P i).locus)ᶜ) :
      Joined a (⟨z,hz⟩ : M.Exterior) := by
    refine ⟨⟨⟨fun t : I => ⟨_,ha t⟩,?_⟩,?_,?_⟩⟩
    · exact (continuous_const.add (continuous_subtypeVal.smul continuous_const)).subtype_mk _
    · apply Subtype.ext
      change a.val + ((0 : I) : ℝ) • _ = _
      simp
    apply Subtype.ext
    change a.val + ((1 : I) : ℝ) • _ = z
    simp
  exact (hj x hx).trans (hj y hy).symm

end Trace
end TwoLink.External.Meridian
