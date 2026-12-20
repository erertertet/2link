module

public import TwoLink.External.MorseRimTop
public import TwoLink.External.MorseFlowCollar

/-!
# A quadratic chart at the absolute minimum of a Morse height
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold Morse

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable
  FibreBody.Height.model FibreBody.Height.smooth_model

variable {B : FibreBody} {H : B.Height}

lemma critical_of_min {x : B.X} (h : ∀ y, H.f x ≤ H.f y) : Critical 3 H.f x := by
  by_contra hn
  obtain ⟨U,_,hu,⟨L⟩⟩ := LocalShift.at_regular H.smooth hn
  have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝[<] 0) (𝓝 (x,(0:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨t,he,hl⟩ := ((ht.eventually (L.change x hu)).and
    (show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin)).exists
  exact (h _).not_gt (he.trans_lt (add_lt_of_neg_right _ hl))

theorem exists_minimum (H : B.Height) : ∃ x ∈ points 3 H.f B.K, ∀ y, H.f x ≤ H.f y := by
  obtain ⟨x,hx,h⟩ := B.compact.exists_isMinOn ⟨_,B.rim_mem (SurgerySpace.pole 2)⟩
    H.smooth.continuous.continuousOn
  have hh (y : B.X) : H.f x ≤ H.f y := by
    by_cases hy : y ∈ B.K
    · exact h hy
    exact ((H.mem _).mp hx).trans (lt_of_not_ge (mt (H.mem _).mpr hy)).le
  exact ⟨x,⟨hx,critical_of_min hh⟩,hh⟩

structure Center (H : B.Height) where
  x : B.X
  mem : x ∈ points 3 H.f B.K
  minimum : ∀ y, H.f x ≤ H.f y
  source : Set B.X
  target : Set (E 3)
  open_source : IsOpen source
  open_target : IsOpen target
  center : x ∈ source
  read : B.X → E 3
  draw : E 3 → B.X
  zero : read x = 0
  into : MapsTo read source target
  back : MapsTo draw target source
  left : ∀ y ∈ source, draw (read y) = y
  right : ∀ v ∈ target, read (draw v) = v
  read_smooth : ∀ y ∈ source, ContMDiffAt (𝓡 3) (𝓡 3) ∞ read y
  draw_smooth : ∀ v ∈ target, ContMDiffAt (𝓡 3) (𝓡 3) ∞ draw v
  formula : ∀ y ∈ source, H.f y = H.f x + ‖read y‖^2

lemma index_zero {x : B.X} (N : Normal 3 H.f x) (h : ∀ y, H.f x ≤ H.f y) :
    N.index = 0 := by
  by_contra hn
  let i : Fin N.index := ⟨0,Nat.pos_of_ne_zero hn⟩
  let v : E N.index := EuclideanSpace.single i (1:ℝ)
  have hv : v ≠ 0 := by simp [v]
  have ht : Tendsto (fun t : ℝ => (t • v,(0:E (3-N.index)))) (𝓝[>] 0) (𝓝 (0,0)) := by
    have hc : Continuous (fun t : ℝ => (t • v,(0:E (3-N.index)))) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,he,hl⟩ := ((ht.eventually (N.e.open_target.eventually_mem N.target_zero)).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hh := (h _).trans_eq (N.inv_formula he)
  simp [hl.ne',hv] at hh

private lemma center_of_zero {x : B.X} (hx : x ∈ points 3 H.f B.K)
    (h : ∀ y, H.f x ≤ H.f y) {k : ℕ}
    (e : PartialDiffeomorph (𝓡 3) 𝓘(ℝ,ModelSpace 3 k) B.X (ModelSpace 3 k) ∞)
    (hm : x ∈ e.source) (hz : e x = 0)
    (hf : ∀ y ∈ e.source, H.f y = H.f x + ‖(e y).2‖^2 - ‖(e y).1‖^2)
    (hk : k = 0) : Nonempty H.Center := by
  subst k
  let j : E 3 → ModelSpace 3 0 := fun v => (0,v)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have he (y : B.X) : j (e y).2 = e y := Prod.ext (Subsingleton.elim _ _) rfl
  refine ⟨⟨x,hx,h,e.source,j ⁻¹' e.target,e.open_source,e.open_target.preimage hj.continuous,
    hm,fun y => (e y).2,e.symm ∘ j,congrArg Prod.snd hz,?_,fun _ hv => e.map_target hv,
    ?_,?_,?_,?_,?_⟩⟩
  · intro y hy
    rw [mem_preimage,he]
    exact e.map_source hy
  · intro y hy
    rw [comp_apply,he]
    exact e.left_inv hy
  · intro v hv
    exact congrArg Prod.snd (e.right_inv hv)
  · intro y hy
    exact contDiffAt_snd.contMDiffAt.comp y
      (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hy))
  · intro v hv
    exact (e.symm.contMDiffOn_toFun.contMDiffAt
      (e.open_target.mem_nhds hv)).comp v (hj.contDiffAt.contMDiffAt)
  intro y hy
  rw [hf y hy,show (e y).1 = 0 from Subsingleton.elim _ _]
  simp

theorem center_exists (H : B.Height) : Nonempty H.Center := by
  obtain ⟨x,hx,hm⟩ := H.exists_minimum
  obtain ⟨N⟩ := H.normal hx
  exact center_of_zero hx hm N.e N.mem N.zero N.formula (index_zero N hm)

namespace Center

variable (P : H.Center)

lemma less : H.f P.x < 1 := (H.interior _).mp (H.critical_interior P.mem)

lemma unique {y : B.X} (hy : H.f y = H.f P.x) : y = P.x :=
  H.distinct ⟨(H.mem _).mpr (hy.trans_le P.less.le),
    critical_of_min (fun z => hy.trans_le (P.minimum z))⟩ P.mem hy

lemma zero_mem : 0 ∈ P.target := P.zero ▸ P.into P.center

lemma inv_formula {v : E 3} (hv : v ∈ P.target) :
    H.f (P.draw v) = H.f P.x + ‖v‖^2 := by
  rw [P.formula _ (P.back hv),P.right _ hv]

lemma low : ∀ᶠ t in 𝓝 (H.f P.x), ∀ y, H.f y ≤ t → y ∈ P.source := by
  have hk := B.compact.inter_right P.open_source.isClosed_compl
  have he : ∀ᶠ t in 𝓝 (H.f P.x), ∀ y ∈ B.K ∩ P.sourceᶜ, t < H.f y := by
    apply hk.eventually_forall_of_forall_eventually
    intro y hy
    exact (isOpen_lt continuous_fst (H.smooth.continuous.comp continuous_snd)).eventually_mem
      ((P.minimum y).lt_of_ne (fun h => hy.2 ((P.unique h.symm).symm ▸ P.center)))
  filter_upwards [he,gt_mem_nhds P.less] with t ht h y hy
  by_contra hn
  exact (ht y ⟨(H.mem _).mpr (hy.trans h.le),hn⟩).not_ge hy

end Center
end TwoLink.External.FibreBody.Height
