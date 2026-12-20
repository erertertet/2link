module

public import TwoLink.External.EngulfTilesGrow
public import TwoLink.External.EngulfStep
public import TwoLink.External.EngulfTransverse

/-!
# Reserving all tiles near an already covered compact set

After a compression of mesh size δ the motion is at most 3δ in the
chosen coordinates. A tile meeting that image adds at most another 3δ.
A single compactness estimate therefore reserves all of them at once.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf

open Set Filter Topology Metric Function Polar
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]

namespace Mesh

def size (m : Mesh 2) := (2+2)/m.δ + 3

lemma size_bound (m : Mesh 2) {z : E 5} (hz : ‖z‖ ≤ m.size) : ‖m.δ • z‖ ≤ 5 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos m.pos]
  apply (mul_le_mul_of_nonneg_left hz m.pos.le).trans
  rw [size,mul_add,mul_div_cancel₀ _ m.pos.ne']
  linarith [m.small]

end Mesh

namespace Cell

variable (e : Cell X) (m : Mesh 2) (p : E 5)

def gridCell : Cell X :=
  let D := Motion.dilation p m.δ m.pos
  let d : E 5 ≃ₘ⟮𝓡 5,𝓡 5⟯ E 5 := ⟨D.map,D.smooth.contMDiff,D.inverse.contMDiff⟩
  ⟨e.map ∘ d,e.inj.comp d.injective,
    fun x => (d.isLocalDiffeomorph x).comp _ _ (e.regular _)⟩

lemma grid_apply (z : E 5) : (e.gridCell m p).map z = (e.center p).map (m.δ • z) :=
  (e.center_apply _ _).symm

lemma included :
    (e.center p).map '' m.good ⊆ Tile.collect (e.gridCell m p) (Tile.grid m.size 2) := by
  rintro _ ⟨_,⟨z,⟨hz,hz'⟩,rfl⟩,rfl⟩
  rw [Mesh.domain,mem_closedBall,dist_zero_right] at hz'
  exact ⟨Tile.code z,Tile.covers hz hz',z,Tile.code_mem z,e.grid_apply m p z⟩

lemma buffer {K U : Set X} (hK : IsClosed K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ z w : E 5, ‖z‖ ≤ 8 → e.map z ∈ K →
      dist w z < η → e.map w ∈ U := by
  let S := closedBall (0:E 5) 8 ∩ e.map ⁻¹' K
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right (hK.preimage e.continuous)
  let V := (fun q : E 5 × E 5 => e.map (q.1 + q.2)) ⁻¹' U
  have hv : IsOpen V := hU.preimage (e.continuous.comp (continuous_fst.add continuous_snd))
  have hh : S ×ˢ ({0} : Set (E 5)) ⊆ V := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    change e.map (x+y) ∈ U
    rw [hy,add_zero]
    exact hs hx.2
  obtain ⟨W,Z,_,hz,hw,h₀,hm⟩ := generalized_tube_lemma hc isCompact_singleton hv hh
  obtain ⟨η,hη,hη'⟩ := Metric.isOpen_iff.mp hz _ (h₀ (mem_singleton _))
  refine ⟨η,hη,?_⟩
  intro z w hz hu hd
  have h₁ : z ∈ S := ⟨by rwa [mem_closedBall,dist_zero_right],hu⟩
  have h₂ : w-z ∈ Z := hη' (by rwa [mem_ball,dist_zero_right,← dist_eq_norm])
  have hg : e.map (z+(w-z)) ∈ U :=
    hm (show (z,w-z) ∈ W ×ˢ Z from ⟨hw h₁,h₂⟩)
  rwa [add_sub_cancel] at hg

lemma preserve {K U : Set X} (hK : IsClosed K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ m : Mesh 2, ∀ p : E 5, ‖p‖ < 1 →
      (e.center p).act m 0 '' K ⊆ U ∧
      ∀ q ∈ Tile.grid m.size 2,
        ¬Disjoint ((e.gridCell m p).map '' q.space) ((e.center p).act m 0 '' K) →
        (e.gridCell m p).map '' q.space ⊆ U := by
  obtain ⟨η,hη,hb⟩ := e.buffer hK hU hs
  obtain ⟨m,hm⟩ := exists_mesh (show (0:ℝ) < 2 by norm_num) (half_pos hη)
  refine ⟨m,?_⟩
  intro p hp
  have protect (w : E 5) (hw : ‖w‖ ≤ 5)
      (hk : (e.center p).map w ∈ (e.center p).act m 0 '' K)
      (y : E 5) (hy : dist y w ≤ 3*m.δ) : (e.center p).map y ∈ U := by
    obtain ⟨x,hx,he⟩ := hk
    have hxe : x ∈ range (e.center p).map :=
      ((e.center p).extend_mem (m.f 0) x).mp ⟨w,he.symm⟩
    obtain ⟨z,rfl⟩ := hxe
    rw [act_map] at he
    have hz : dist w z ≤ 3*m.δ := (e.center p).inj he ▸ m.close 0 z
    rw [center_apply] at hx ⊢
    have hdist := dist_triangle z w 0
    rw [dist_zero_right,dist_zero_right,dist_comm z] at hdist
    apply hb (p+z) _ _ hx
    · rw [dist_add_left]
      linarith [dist_triangle y w z]
    · linarith [norm_add_le p z,m.small]
  constructor
  · rintro y ⟨x,hx,rfl⟩
    by_cases he : x ∈ range (e.center p).map
    · obtain ⟨z,rfl⟩ := he
      rw [act_map]
      by_cases h : ‖z‖ ≤ 2+2
      · have hw := dist_triangle (m.f 0 z) z 0
        rw [dist_zero_right,dist_zero_right] at hw
        exact protect _ (by linarith [m.close 0 z,m.small])
          ⟨_,hx,(e.center p).act_map m 0 z⟩ _ (by rw [dist_self]; exact mul_nonneg (by norm_num) m.pos.le)
      rw [m.fixed _ (not_le.mp h).le]
      exact hs hx
    rw [act,extend_out _ _ he]
    exact hs hx
  intro q hq hd
  obtain ⟨_,⟨z,hz,rfl⟩,hk⟩ := not_disjoint_iff.mp hd
  rw [grid_apply] at hk
  rintro _ ⟨y,hy,rfl⟩
  rw [grid_apply]
  apply protect _ (m.size_bound (hq.1 z hz)) hk
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos m.pos,← dist_eq_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right (Tile.close hy hz) m.pos.le

end Cell

end TwoLink.External.Engulf
