module

public import TwoLink.External.CurvePath
public import TwoLink.External.DiskLocal

/-!
# Moving a point in an open part of a smooth surface

Chart-supported translations carry one point to any nearby point.
The induced equivalence relation is constant on path components.
The diffeomorphisms fix a neighborhood of each excluded point.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Filter Topology Function Metric Manifold Polar
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X]

namespace Support

variable (e : OpenPartialHomeomorph X (E 2)) {K : Set (E 2)} {A : Motion 2}

open Classical in
def shift (A : Motion 2) (x : X) := if x ∈ e.source then e.symm (A.map (e x)) else x

lemma maps (hK : K ⊆ e.target) (ha : ∀ v ∉ K, A.map v = v) :
    MapsTo A.map e.target e.target := by
  intro v hv
  by_contra h
  have he := ha (A.map v) (fun h' => h (hK h'))
  exact h ((A.map.injective he).symm ▸ hv)

lemma shift_inverse (hK : K ⊆ e.target) (ha : ∀ v ∉ K, A.map v = v) :
    LeftInverse (shift e A.symm) (shift e A) := by
  intro x
  by_cases hx : x ∈ e.source
  · have hr := maps e hK ha (e.map_source hx)
    unfold shift
    rw [ite_eq_left hx,ite_eq_left (e.map_target hr),e.right_inv hr]
    exact (congrArg e.symm (A.map.symm_apply_apply _)).trans (e.left_inv hx)
  · unfold shift
    rw [ite_eq_right hx,ite_eq_right hx]

variable [T2Space X]

lemma shift_fixed (hk : IsCompact K) (hK : K ⊆ e.target) (ha : ∀ v ∉ K, A.map v = v)
    {x} (hx : x ∉ e.symm '' K) : shift e A =ᶠ[𝓝 x] id := by
  have hc := hk.image_of_continuousOn (e.continuousOn_symm.mono hK)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  by_cases h : y ∈ e.source
  · have he : e y ∉ K := fun h' => hy ⟨_,h',e.left_inv h⟩
    rw [shift,ite_eq_left h,ha _ he,e.left_inv h]
    rfl
  · exact ite_eq_right h

variable [ChartedSpace (E 2) X] [IsManifold (𝓡 2) ∞ X]

lemma shift_smooth (hk : IsCompact K) {a : X} (hK : K ⊆ (chartAt (E 2) a).target)
    (ha : ∀ v ∉ K, A.map v = v) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (shift (chartAt (E 2) a) A) := by
  intro x
  let c := chartAt (E 2) a
  by_cases hx : x ∈ c.source
  · have hy := maps c hK ha (c.map_source hx)
    have h₁ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c x :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
    have h₂ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm (A.map (c x)) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hy)
    apply (h₂.comp x ((A.smooth.contMDiff _).comp x h₁)).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact ite_eq_left hy
  · apply contMDiffAt_id.congr_of_eventuallyEq
    apply shift_fixed c hk hK ha
    rintro ⟨u,hu,rfl⟩
    exact hx (c.map_target (hK hu))

def transfer (hk : IsCompact K) {a : X} (hK : K ⊆ (chartAt (E 2) a).target)
    (ha : ∀ v ∉ K, A.map v = v) : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X :=
  let hinv : ∀ v ∉ K, A.symm.map v = v := fun v hv => A.map.symm_apply_eq.mpr (ha v hv).symm
  let c := chartAt (E 2) a
  ⟨⟨shift c A,shift c A.symm,shift_inverse c hK ha,shift_inverse c hK hinv⟩,
    shift_smooth hk hK ha,shift_smooth hk hK hinv⟩

end Support

variable [ChartedSpace (E 2) X] {V : Set X} {x y z : X}

def Moves (V : Set X) (x y : X) : Prop :=
  ∃ A : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X, A x = y ∧ ∀ z ∉ V, A =ᶠ[𝓝 z] id

lemma Moves.trans (h : Moves V x y) (k : Moves V y z) : Moves V x z := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨A.trans B,(congrArg B hA).trans hB,fun w hw => ?_⟩
  filter_upwards [h w hw,k w hw] with t ht ht'
  exact (congrArg B ht).trans ht'

lemma Moves.symm (h : Moves V x y) : Moves V y x := by
  obtain ⟨A,rfl,h⟩ := h
  refine ⟨A.symm,A.symm_apply_apply _,fun w hw => ?_⟩
  filter_upwards [h w hw] with t ht
  exact (congrArg A.symm ht.symm).trans (A.symm_apply_apply _)

variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

theorem moves_of_joined (hV : IsOpen V) (hx : x ∈ V) (h : JoinedIn V x y) : Moves V x y := by
  have hc := (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
  refine hc.induction₂ (Moves V) ?_ (fun _ _ _ _ _ _ h k => h.trans k)
    (fun _ _ _ _ h => h.symm) (mem_pathComponentIn_self hx) h
  intro a ha
  let e := chartAt (E 2) a
  have hs : a ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hs
  have hn : e.target ∩ (e.symm ⁻¹' V) ∈ 𝓝 (e a) := by
    refine inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds ?_)
    rw [e.left_inv hs]
    exact hV.mem_nhds (pathComponentIn_subset ha)
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have hb := (e.continuousAt hs).preimage_mem_nhds (ball_mem_nhds _ hr)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hs),
    mem_nhdsWithin_of_mem_nhds hb] with b hbs hbt
  let f (v : E 2) := v + (e b - e a)
  have hf : f (e a) = e b := add_sub_cancel _ _
  have hd : 0 < LinearMap.det (fderiv ℝ f (e a)).toLinearMap := by
    rw [show fderiv ℝ f (e a) = _ from ((hasFDerivAt_id (e a)).add_const (e b-e a)).fderiv]
    exact show 0 < LinearMap.det (LinearMap.id : E 2 →ₗ[ℝ] E 2) by simp
  obtain ⟨A,hA,hfix⟩ := Motion.localize hr univ_mem (by unfold f; fun_prop) hd (hf ▸ hbt)
  have hK := hsub.trans inter_subset_left
  have hk := isCompact_closedBall (e a) r
  have ha (v) (hv : v ∉ closedBall (e a) r) : A.map v = v :=
    hfix v (fun h => hv (ball_subset_closedBall h))
  refine ⟨Support.transfer hk hK ha,?_,fun z hz => Support.shift_fixed e hk hK ha ?_⟩
  · change Support.shift e A a = b
    rw [Support.shift,ite_eq_left hs,hA.eq_of_nhds,hf,e.left_inv hbs]
  · rintro ⟨u,hu,rfl⟩
    exact hz (hsub hu).2

end TwoLink.External.Curve
