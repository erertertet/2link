module

public import TwoLink.External.SiteHeight

/-!
# Accounting for all critical points after surgery

The old critical points retain their critical values and their chosen
normal forms. The additional ones are determined entirely by the
function on the inserted open tube.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Site.Edit

open Set Function Filter Topology Manifold SurgerySpace Metric Morse
open scoped Topology Manifold ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold

variable {B : FibreBody} {P : B.Site} {H : B.Height} (A : P.Edit H)

lemma positive (y : P.result.X) : 0 < A.f y := by
  rcases P.cases_result y with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
  · rw [A.transfer hx]; exact H.pos _
  rw [A.insert hz]; exact (A.inside _ hz).1

lemma region (y : P.result.X) : y ∈ P.result.K ↔ A.f y ≤ 1 := by
  rcases P.cases_result y with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
  · rw [A.transfer hx,← H.mem]; exact P.t.transfer_mem P.mem (P.far_old hx)
  rw [A.insert hz]
  exact iff_of_true (interior_subset (P.insert_int _)) (A.inside _ hz).2.le

lemma inside_region (y : P.result.X) : y ∈ interior P.result.K ↔ A.f y < 1 := by
  rcases P.cases_result y with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
  · rw [A.transfer hx,← H.interior]; exact P.transfer_int (P.far_old hx)
  rw [A.insert hz]
  exact iff_of_true (P.insert_int _) (A.inside _ hz).2

lemma rim : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, A.f (P.result.c (x,t)) = 1-t := by
  filter_upwards [P.far_rim,H.rim] with t ht hu x
  exact (A.transfer (ht x)).trans (hu x)

include A in
lemma far_of_old {x : B.X} (hx : x ∈ points 3 H.f B.K) : x ∈ P.far := by
  rintro ⟨z,⟨-,hz⟩,rfl⟩
  exact A.clear z (mem_closedBall_zero_iff.mp hz) hx.2

lemma transfer_critical {x : B.X} (hx : x ∈ P.far) :
    Critical 3 A.f (P.t.transfer x) ↔ Critical 3 H.f x :=
  critical_pull (P.t.transfer_local P.smooth rfl (P.far_old hx)) (A.transfer_near hx) A.smooth_f

lemma transfer_normal {x : B.X} (hx : x ∈ points 3 H.f B.K) (N : Normal 3 H.f x) :
    ∃ M : Normal 3 A.f (P.t.transfer x), M.index = N.index ∧
      ∀ᶠ y in 𝓝 x, HEq (M.e (P.t.transfer y)) (N.e y) :=
  N.push (P.t.transfer_local P.smooth rfl (P.far_old (A.far_of_old hx)))
    (A.transfer_near (A.far_of_old hx))

def added : Set (Patch 1 1) := {z | ‖z.2‖ < 2 ∧ mvfderiv (Model 1 1) A.g z = 0}

lemma patch_critical {X : Type} [TopologicalSpace X] [ChartedSpace (E 3) X]
    {e : Patch 1 1 → X} {g : Patch 1 1 → ℝ} {f : X → ℝ} {z : Patch 1 1}
    (he : IsLocalDiffeomorphAt (Model 1 1) (𝓡 3) ∞ e z) (hf : Smooth 3 f)
    (heq : f ∘ e =ᶠ[𝓝 z] g) : Critical 3 f (e z) ↔ mvfderiv (Model 1 1) g z = 0 := by
  have hd := mvfderiv_comp z ((hf _).mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
  have h' : mvfderiv (Model 1 1) (f ∘ e) z = mvfderiv (Model 1 1) g z := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  rw [h'] at hd
  unfold Critical
  rw [hd]
  constructor
  · intro h
    rw [h,ContinuousLinearMap.zero_comp]
  intro h
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (he.mfderivToContinuousLinearEquiv (by simp)).surjective v
  exact DFunLike.congr_fun h u

lemma insert_critical {z : Patch 1 1} (hz : ‖z.2‖ < 2) :
    Critical 3 A.f (P.t.insert z) ↔ mvfderiv (Model 1 1) A.g z = 0 :=
  patch_critical (P.t.insert_local P.smooth rfl z) A.smooth_f (A.insert_near hz)

theorem points_eq : points 3 A.f P.result.K =
    P.t.transfer '' points 3 H.f B.K ∪ P.t.insert '' A.added := by
  ext y
  constructor
  · intro h
    rcases P.cases_result y with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
    · exact .inl ⟨x,⟨(P.t.transfer_mem P.mem (P.far_old hx)).mp h.1,
        (A.transfer_critical hx).mp h.2⟩,rfl⟩
    exact .inr ⟨z,⟨hz,(A.insert_critical hz).mp h.2⟩,rfl⟩
  rintro (⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩)
  · have hm := A.far_of_old hx
    exact ⟨(P.t.transfer_mem P.mem (P.far_old hm)).mpr hx.1,
      (A.transfer_critical hm).mpr hx.2⟩
  exact ⟨interior_subset (P.insert_int z),(A.insert_critical hz.1).mpr hz.2⟩

lemma install {z : Patch 1 1} (hz : ‖z.2‖ < 2) {k : ℕ} (hk : k ≤ 3)
    {d : Patch 1 1 → ModelSpace 3 k}
    (hd : IsLocalDiffeomorphAt (Model 1 1) 𝓘(ℝ,ModelSpace 3 k) ∞ d z)
    (h₀ : d z = 0)
    (hg : ∀ᶠ w in 𝓝 z, A.g w = A.g z + ‖(d w).2‖^2 - ‖(d w).1‖^2) :
    ∃ N : Normal 3 A.f (P.t.insert z), N.index = k ∧
      ∀ᶠ w in 𝓝 z, HEq (N.e (P.t.insert w)) (d w) := by
  have he := P.t.insert_local P.smooth (n := 3) rfl z
  have hi := he.localInverse_isLocalDiffeomorphAt
  have hx := he.localInverse_left_inv he.localInverse_mem_target
  have hm : IsLocalDiffeomorphAt (Model 1 1) 𝓘(ℝ,ModelSpace 3 k) ∞ d
      (he.localInverse (P.t.insert z)) := by
    rw [hx]
    exact hd
  have hd₀ : (d ∘ he.localInverse) (P.t.insert z) = 0 := by rw [comp_apply,hx,h₀]
  have hv : Tendsto he.localInverse (𝓝 (P.t.insert z)) (𝓝 z) := by
    simpa only [hx] using he.continuousAt_localInverse.tendsto
  have ha : ∀ᶠ y in 𝓝 (P.t.insert z), A.f y = A.f (P.t.insert z) +
      ‖((d ∘ he.localInverse) y).2‖^2 - ‖((d ∘ he.localInverse) y).1‖^2 := by
    filter_upwards [through he (A.insert_near hz),hv.eventually hg] with y hy hy'
    rw [hy,A.insert hz]
    exact hy'
  obtain ⟨N,hn,hj⟩ := Normal.make hk (hi.comp _ _ hm) hd₀ ha
  refine ⟨N,hn,?_⟩
  filter_upwards [he.contMDiffAt.continuousAt.eventually hj,
    he.localInverse_eventuallyEq_left] with w hw he'
  exact hw.trans (heq_of_eq (congrArg d he'))

structure Valid : Prop where
  finite : A.added.Finite
  normal : ∀ z ∈ A.added, Nonempty (Normal 3 A.f (P.t.insert z))
  inj : InjOn A.g A.added
  separate : ∀ x ∈ points 3 H.f B.K, ∀ z ∈ A.added, H.f x ≠ A.g z

variable {A} (h : A.Valid)

include h in
lemma Valid.morse : MorseOn 3 A.f P.result.K := by
  intro y hy
  rw [A.points_eq] at hy
  rcases hy with ⟨x,hx,rfl⟩ | ⟨z,hz,rfl⟩
  · obtain ⟨N,_,_⟩ := A.transfer_normal hx (H.normal hx).some
    exact (N.converse A.smooth_f).2
  exact ((h.normal z hz).some.converse A.smooth_f).2

include h in
lemma Valid.distinct : InjOn A.f (points 3 A.f P.result.K) := by
  rw [A.points_eq]
  rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) he
  · rw [A.transfer (A.far_of_old hx),A.transfer (A.far_of_old hy)] at he
    exact congrArg _ (H.distinct hx hy he)
  · rw [A.transfer (A.far_of_old hx),A.insert hy.1] at he
    exact (h.separate x hx y hy he).elim
  · rw [A.insert hx.1,A.transfer (A.far_of_old hy)] at he
    exact (h.separate y hy x hx he.symm).elim
  rw [A.insert hx.1,A.insert hy.1] at he
  exact congrArg _ (h.inj hx hy he)

def Valid.height : P.result.Height where
  f := A.f
  smooth := A.smooth_f
  pos := A.positive
  mem := A.region
  interior := A.inside_region
  rim := A.rim
  morse := h.morse
  finite := by
    rw [A.points_eq]
    exact (H.finite.image _).union (h.finite.image _)
  distinct := h.distinct

lemma valid_of_empty (he : A.added = ∅) : A.Valid := by
  constructor
  · rw [he]; exact finite_empty
  · rw [he]; simp
  · rw [he]; exact injOn_empty _
  rw [he]; simp

end TwoLink.External.FibreBody.Site.Edit
