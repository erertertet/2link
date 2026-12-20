module

public import TwoLink.External.EngulfSweepMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth extension along an embedded parameter set

An injective derivative gives a smooth left inverse locally by projecting
onto the tangent space. For a compact parameter set on which the map is
injective, a partition of unity extends any smooth velocity to the ambient
space without changing it on the image.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {A D Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : A → Y} {x : A} {K : Set A}

omit [FiniteDimensional ℝ A] in
theorem project {L : A →L[ℝ] Y} (hl : Injective L) :
    ∃ P : Y →L[ℝ] A, LeftInverse P L := by
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hl)
  exact ⟨P.toContinuousLinearMap,fun a => DFunLike.congr_fun hP a⟩

theorem local_left (hs : ∀ᶠ a in 𝓝 x, ContDiffAt ℝ ∞ F a)
    (hi : Injective (fderiv ℝ F x)) :
    ∃ L : Y → A, (∀ᶠ a in 𝓝 x, L (F a) = a) ∧
      ∀ᶠ y in 𝓝 (F x), ContDiffAt ℝ ∞ L y := by
  obtain ⟨P,hP⟩ := project hi
  let f := P ∘ F
  have hf : ∀ᶠ a in 𝓝 x, ContDiffAt ℝ ∞ f a :=
    hs.mono fun a h => P.contDiff.contDiffAt.comp a h
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap x := by
    rw [show (ContinuousLinearEquiv.refl ℝ A).toContinuousLinearMap =
      P.comp (fderiv ℝ F x) from ContinuousLinearMap.ext fun a => (hP a).symm]
    exact P.hasFDerivAt.comp x (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let e := hf.self_of_nhds.toOpenPartialHomeomorph f hd (by simp)
  have hx : x ∈ e.source := hf.self_of_nhds.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hn : (fderiv ℝ f x).IsInvertible := ⟨_,hd.fderiv.symm⟩
  have he := (hf.self_of_nhds.continuousAt_fderiv (by simp)).eventually hn.eventually_nhds
  have ht : Tendsto e.symm (𝓝 (f x)) (𝓝 x) := by
    conv_rhs => rw [← e.left_inv hx]
    exact e.symm.continuousAt (e.map_source hx)
  refine ⟨e.symm ∘ P,(e.open_source.eventually_mem hx).mono fun _ h => e.left_inv h,?_⟩
  have hc : ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ e.symm y := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),ht.eventually hf,
      ht.eventually he] with y hy hf' hi'
    obtain ⟨T,hT⟩ := hi'
    have hd' : HasFDerivAt e T.toContinuousLinearMap (e.symm y) :=
      hT.symm ▸ (hf'.differentiableAt (by simp)).hasFDerivAt
    exact e.contDiffAt_symm hy hd' hf'
  exact (P.continuous.continuousAt.eventually hc).mono fun y h =>
    h.comp y P.contDiff.contDiffAt

def Regular (F : A → Y) (K : Set A) : Prop :=
  InjOn F K ∧ ∀ x ∈ K, (∀ᶠ a in 𝓝 x, ContDiffAt ℝ ∞ F a) ∧ Injective (fderiv ℝ F x)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y] in
lemma Regular.cont (h : Regular F K) : ContinuousOn F K :=
  fun x hx => (h.2 x hx).1.self_of_nhds.continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ D] in
theorem Regular.extend (h : Regular F K) (hk : IsCompact K) {w : A → D}
    (hw : ∀ x ∈ K, ∀ᶠ a in 𝓝 x, ContDiffAt ℝ ∞ w a) :
    ∃ V : Y → D, ContDiff ℝ ∞ V ∧ ∀ x ∈ K, V (F x) = w x := by
  let t (y : Y) : Set D := {v | ∀ x ∈ K, F x = y → v = w x}
  have hv (y : Y) : Convex ℝ (t y) := by
    intro u hu v hv a b ha hb he x hx hxy
    rw [hu x hx hxy,hv x hx hxy,← add_smul,he,one_smul]
  have loc (y : Y) : ∃ U ∈ 𝓝 y, ∃ g : Y → D, ContMDiffOn 𝓘(ℝ,Y) 𝓘(ℝ,D) ∞ g U ∧
      ∀ z ∈ U, g z ∈ t z := by
    by_cases hy : y ∈ F '' K
    · obtain ⟨x,hx,rfl⟩ := hy
      obtain ⟨L,hl,hd⟩ := local_left (h.2 x hx).1 (h.2 x hx).2
      have hg : Tendsto L (𝓝 (F x)) (𝓝 x) := by
        conv_rhs => rw [← hl.self_of_nhds]
        exact hd.self_of_nhds.continuousAt
      obtain ⟨S,hS,hs,hxs⟩ := _root_.mem_nhds_iff.mp hl
      have hn : F x ∉ F '' (K \ S) := by
        rintro ⟨a,ha,he⟩
        exact ha.2 ((h.1 ha.1 hx he).symm ▸ hxs)
      have hc := ((hk.diff hs).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
      let U := {y | ContDiffAt ℝ ∞ L y ∧ ContDiffAt ℝ ∞ w (L y)} ∩ (F '' (K \ S))ᶜ
      refine ⟨U,inter_mem (hd.and (hg.eventually (hw x hx))) (hc.isOpen_compl.mem_nhds hn),
        w ∘ L,contMDiffOn_iff_contDiffOn.mpr ?_,?_⟩
      · exact fun z hz => (hz.1.2.comp z hz.1.1).contDiffWithinAt
      · rintro _ hz a ha rfl
        have has : a ∈ S := by
          by_contra hna
          exact hz.2 ⟨a,⟨ha,hna⟩,rfl⟩
        exact congrArg w (hS has)
    · have hc := (hk.image_of_continuousOn h.cont).isClosed
      exact ⟨(F '' K)ᶜ,hc.isOpen_compl.mem_nhds hy,fun _ => 0,contMDiffOn_const,
        fun _ hz a ha he => (hz ⟨a,ha,he⟩).elim⟩
  obtain ⟨V,hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,Y)
    (n := ⊤) hv loc
  exact ⟨V,contMDiff_iff_contDiff.mp V.contMDiff,fun x hx => hV _ _ hx rfl⟩

end TwoLink.External.Engulf.Sweep
