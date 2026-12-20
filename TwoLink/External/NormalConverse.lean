module

public import TwoLink.External.NormalHessian
public import TwoLink.External.MorseRimInverse
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The converse to the local Morse lemma

Use a signed quadratic model in an arbitrary smooth chart to verify
the intrinsic critical point and the Hessian condition in the manifold
atlas. This direction lets us install new critical points explicitly.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open Function Set Filter Topology Manifold NormalForm
open scoped ContDiff Topology Manifold

variable {n k : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
  [TopologicalSpace Y] [ChartedSpace (E n) Y] {f : X → ℝ} {x : X}

namespace Normal

lemma make {d : X → ModelSpace n k} (hk : k ≤ n)
    (he : IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ,ModelSpace n k) ∞ d x)
    (hz : d x = 0) (h : ∀ᶠ z in 𝓝 x, f z = f x + ‖(d z).2‖^2 - ‖(d z).1‖^2) :
    ∃ N : Normal n f x, N.index = k ∧ ∀ᶠ z in 𝓝 x, HEq (N.e z) (d z) := by
  obtain ⟨D,hx,hd⟩ := he
  let U := {z | f z = f x + ‖(d z).2‖^2 - ‖(d z).1‖^2}
  let e := D.toOpenPartialHomeomorph.restr U
  let E' : PartialDiffeomorph (𝓡 n) 𝓘(ℝ,ModelSpace n k) X (ModelSpace n k) ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,
      D.contMDiffOn_toFun.mono (by
        unfold e
        rw [OpenPartialHomeomorph.restr_source]
        exact inter_subset_left),
      D.symm.contMDiffOn_toFun.mono (by
        change e.target ⊆ D.target
        unfold e
        rw [OpenPartialHomeomorph.restr_target]
        exact inter_subset_left)⟩
  have hs : E'.source = D.source ∩ interior U :=
    OpenPartialHomeomorph.restr_source _ _
  have hE : ∀ z ∈ E'.source, E' z = d z := fun z h' =>
    (hd ((show z ∈ D.source ∩ interior U from hs ▸ h').1)).symm
  have hm : x ∈ E'.source := hs.symm ▸ ⟨hx,mem_interior_iff_mem_nhds.mpr h⟩
  refine ⟨⟨k,hk,E',hm,(hE _ hm).trans hz,?_⟩,rfl,?_⟩
  · intro z h'
    rw [hE _ h']
    rw [hs] at h'
    exact interior_subset h'.2
  filter_upwards [E'.open_source.mem_nhds hm] with z h'
  exact heq_of_eq (hE _ h')

lemma pull {g : Y → ℝ} {e : X → Y} (N : Normal n g (e x))
    (he : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e x)
    (h : f =ᶠ[𝓝 x] g ∘ e) :
    ∃ M : Normal n f x, M.index = N.index ∧ ∀ᶠ z in 𝓝 x, HEq (M.e z) (N.e (e z)) := by
  refine make N.le (he.comp _ _ (N.e.isLocalDiffeomorphAt _ _ _ N.mem)) N.zero ?_
  filter_upwards [h,he.contMDiffAt.continuousAt (N.e.open_source.mem_nhds N.mem)] with z hz hz'
  rw [hz,h.self_of_nhds,comp_apply,comp_apply,N.formula _ hz']

lemma vector_bijective {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {u : A → B} {a : A}
    (hu : IsLocalDiffeomorphAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ u a) :
    Bijective (fderiv ℝ u a) := by
  have h : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) u a) :=
    (hu.mfderivToContinuousLinearEquiv (by simp)).bijective
  rw [mfderiv_eq_fderiv] at h
  let C := NormedSpace.fromTangentSpace (𝕜 := ℝ) a
  let D := NormedSpace.fromTangentSpace (𝕜 := ℝ) (u a)
  have he := D.bijective.comp (h.comp C.symm.bijective)
  convert he using 1
  ext v
  simp [C,D]

variable [IsManifold (𝓡 n) ∞ X]

theorem converse (N : Normal n f x) (hf : Morse.Smooth n f) :
    Critical n f x ∧ Nondegenerate n f x := by
  let c := chart n x
  let C : PartialDiffeomorph (𝓡 n) (𝓡 n) X (E n) ∞ :=
    ⟨c.toPartialEquiv,c.open_source,c.open_target,contMDiffOn_chart,contMDiffOn_chart_symm⟩
  let D := C.symm.trans N.e
  have hx : x ∈ c.source := mem_chart_source _ _
  have hd : c x ∈ D.source := by
    refine ⟨c.map_source hx,?_⟩
    change c.symm (c x) ∈ N.e.source
    rw [c.left_inv hx]
    exact N.mem
  have hs : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ D y :=
    (D.open_source.eventually_mem hd).mono fun _ hy => contMDiffAt_iff_contDiffAt.mp
      (D.contMDiffOn_toFun.contMDiffAt (D.open_source.mem_nhds hy))
  let u := fun y => (D y).1
  let v := fun y => (D y).2
  have he : D (c x) = 0 := by
    change N.e (c.symm (c x)) = _
    rw [c.left_inv hx,N.zero]
  have hu : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ u y := hs.mono fun _ h => h.fst
  have hv : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ v y := hs.mono fun _ h => h.snd
  have hb : Bijective ((fderiv ℝ u (c x)).prod (fderiv ℝ v (c x))) := by
    rw [← ((hu.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hv.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact vector_bijective (D.isLocalDiffeomorphAt _ _ _ hd)
  have hg : ∀ᶠ y in 𝓝 (c x), (f ∘ c.symm) y = f x + ‖v y‖^2 - ‖u y‖^2 := by
    filter_upwards [D.open_source.mem_nhds hd] with y hy
    exact N.formula _ hy.2
  obtain ⟨h₁,h₂⟩ := quadratic hu hv (congrArg Prod.fst he) (congrArg Prod.snd he) hb hg
  exact ⟨(critical_iff hf hx).mpr h₁,⟨x,hx,h₂⟩⟩

end Normal
end TwoLink.External.Morse
