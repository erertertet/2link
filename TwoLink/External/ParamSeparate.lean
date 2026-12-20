module

public import TwoLink.External.ParamPointed

/-!
# A separating pair of normal coordinates

After shrinking a neighborhood of the pole, any fibre of a level map
meeting it is a singleton. Away from the neighborhood we can use the
two stereographic coordinates unchanged. They cut off smoothly at the
pole.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Param

open Function Set Filter Topology Metric Manifold
open scoped ContDiff Topology Manifold

variable {q : Sphere 2} {a b : Self} (A : Deform q a b)

theorem Deform.inside :
    ∃ W ∈ 𝓝 q, ∀ x ∈ W, ∀ t ∈ times,
      (∀ y, A.f (x,t) = A.f (y,t) → x = y) ∧
      Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => A.f (y,t)) x) := by
  obtain ⟨U,hu,hi⟩ := uniform (q := q) (f := A.f)
    (fun _ _ => Eventually.of_forall A.smooth) (fun t _ => A.reg t)
  let C := (interior U)ᶜ ×ˢ times
  have hc : IsCompact C := isOpen_interior.isClosed_compl.isCompact.prod isCompact_Icc
  have hn : q ∉ A.f '' C := by
    rintro ⟨⟨x,t⟩,⟨hx,_⟩,he⟩
    exact hx ((A.pole x t).mp he ▸ mem_interior_iff_mem_nhds.mpr hu)
  have ho := (hc.image A.smooth.continuous).isClosed.isOpen_compl.preimage A.smooth.continuous
  have hs : {q} ×ˢ times ⊆ A.f ⁻¹' (A.f '' C)ᶜ := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    exact show A.f (x,t) ∉ A.f '' C by rw [(A.pole x t).mpr hx];exact hn
  obtain ⟨V,T,hv,_,hq,ht,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  refine ⟨U ∩ V,inter_mem hu (hv.mem_nhds (hq (mem_singleton _))),fun x hx t ht' =>
    ⟨fun y he => ?_,(hi t ht').2 x hx.1⟩⟩
  have hy : y ∈ interior U := by
    by_contra hy
    exact h (show (x,t) ∈ V ×ˢ T from ⟨hx.2,ht ht'⟩) ⟨(y,t),⟨hy,ht'⟩,he.symm⟩
  exact (hi t ht').1 hx.1 (interior_subset hy) he

structure Separation (A : Deform q a b) where
  W : Set (Sphere 2)
  read : Sphere 2 → E 2
  smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ read
  good : ∀ x ∈ W, ∀ t ∈ times, (∀ y, A.f (x,t) = A.f (y,t) → x = y) ∧
      Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => A.f (y,t)) x)
  away : ∀ x ∉ W, x ≠ q ∧ read =ᶠ[𝓝 x] chart q

theorem Deform.separate : Nonempty (Separation A) := by
  obtain ⟨W,hw,h⟩ := A.inside
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hw
  obtain ⟨u,hu,hq,hz,_⟩ := bump (closedBall_mem_nhds q hr)
  let f (x : Sphere 2) := (1-u x) • chart q x
  refine ⟨⟨W,f,?_,h,?_⟩⟩
  · intro x
    by_cases hx : x = q
    · subst x
      apply (contMDiffAt_const (c := (0:E 2))).congr_of_eventuallyEq
      filter_upwards [hq] with y hy
      simp [f,hy]
    exact ((contMDiffAt_const (c := (1:ℝ))).sub (hu x)).smul (chart_smooth q hx)
  intro x hx
  refine ⟨fun he => hx (he.symm ▸ mem_of_mem_nhds hw),?_⟩
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (mt (@hs x) hx)] with y hy
  simp [f,hz y hy]

namespace Separation

variable {A} (S : Separation A)

lemma unique {t : ℝ} (ht : t ∈ times) {x y : Sphere 2}
    (he : A.f (x,t) = A.f (y,t)) (hr : S.read x = S.read y) : x = y := by
  by_cases hx : x ∈ S.W
  · exact (S.good x hx t ht).1 y he
  by_cases hy : y ∈ S.W
  · exact ((S.good y hy t ht).1 x he.symm).symm
  obtain ⟨hx',hx''⟩ := S.away _ hx
  obtain ⟨hy',hy''⟩ := S.away _ hy
  exact (chart q).injOn (chart_mem _ hx') (chart_mem _ hy')
    (hx''.self_of_nhds.symm.trans (hr.trans hy''.self_of_nhds))

lemma regular (x : Sphere 2) {t : ℝ} (ht : t ∈ times) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (fun y => A.f (y,t)) x) ∨
      Injective (mfderiv (𝓡 2) (𝓡 2) S.read x) := by
  by_cases hx : x ∈ S.W
  · exact Or.inl (S.good x hx t ht).2
  obtain ⟨hn,he⟩ := S.away _ hx
  right
  rw [he.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 2)]
  exact (tangentSpaceCast _ _ _).injective.comp (chart_regular q hn)

end Separation
end TwoLink.External.Param
