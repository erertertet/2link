module

public import TwoLink.External.SingularLocalOrientation
public import TwoLink.External.ComplementNormal
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Top integral homology of a compact simply connected manifold

On a connected manifold a top cycle vanishing at one point vanishes
at every point. Combining this with the compact fundamental chain gives
an integral generator of the top group. In particular this applies to
the product of the two spheres in a surgery shell.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Local

open Set Metric Topology SphereCharts Function External.Diag
open Ambient (H)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}

theorem modeled_charted (n : ℕ) [ChartedSpace (Space n) X] :
    Modeled n (univ : Set X) := by
  intro x _
  let e := chartAt (Space n) x
  have hx : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let b := ball (e x) r
  let g : Space n ≃ₜ b := by
    let j := (OpenPartialHomeomorph.univBall (E := Space n) (e x) r).toHomeomorphSourceTarget
    rw [OpenPartialHomeomorph.univBall_target _ hr,
      OpenPartialHomeomorph.univBall_source] at j
    exact (Homeomorph.Set.univ _).symm.trans j
  let f := e.symm.source.domRestrict e.symm ∘ inclusion hs ∘ g
  have hf : IsOpenEmbedding f := e.symm.isOpenEmbedding_restrict.comp
    ((IsOpenEmbedding.inclusion hs (isOpen_ball.preimage continuous_subtypeVal)).comp
      g.isOpenEmbedding)
  obtain ⟨v,hv⟩ := g.surjective ⟨e x,mem_ball_self hr⟩
  exact ⟨⟨f,hf.continuous⟩,hf,v,by
    change e.symm (g v).val = x
    rw [hv]
    exact e.left_inv hx⟩

theorem Modeled.prod (h : Modeled n (univ : Set X)) (k : Modeled m (univ : Set Y)) :
    Modeled (n+m) (univ : Set (X × Y)) := by
  let d : Space (n+m) ≃L[ℝ] (Space n × Space m) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin])
  rintro ⟨x,y⟩ _
  obtain ⟨f,hf,u,rfl⟩ := h x (mem_univ _)
  obtain ⟨g,hg,v,rfl⟩ := k y (mem_univ _)
  have he := (hf.prodMap hg).comp d.toHomeomorph.isOpenEmbedding
  refine ⟨⟨_,he.continuous⟩,he,d.symm (u,v),?_⟩
  change Prod.map f g (d (d.symm (u,v))) = _
  rw [d.apply_symm_apply]
  rfl

lemma bdy_all {a : Chain n X} : a ∈ Bdy n univ ↔ ∃ z, d n z = a := by
  rw [bdy_iff,compl_univ]
  exact ⟨fun ⟨z,h⟩ => ⟨z,(sub_eq_zero.mp (inside_empty h)).symm⟩,
    fun ⟨z,h⟩ => ⟨z,by rw [h,sub_self]; exact Inside.zero⟩⟩

lemma cyc_all {a : Chain (n+1) X} : a ∈ Cyc (n+1) univ ↔ d n a = 0 := by
  rw [mem_relative,compl_univ]
  exact ⟨inside_empty,fun h => by rw [h]; exact Inside.zero⟩

variable [T2Space X]

theorem top_vanish [PreconnectedSpace X] (h : Modeled (n+2) (univ : Set X))
    {a : Chain (n+2) X} (ha : a ∈ Cyc (n+2) univ) {x : X} (hx : a ∈ Bdy (n+2) {x}) :
    ∀ y : X, a ∈ Bdy (n+2) {y} := by
  let S := {y : X | a ∈ Bdy (n+2) {y}}
  have ho : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨U,hu,huy,e⟩ := bdy_neighborhood (show a ∈ Bdy (n+2) {y} from hy)
    exact ⟨U,fun _ hz => bdy_mono (singleton_subset_iff.mpr hz) e,hu,huy (mem_singleton y)⟩
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨U,hu,huy,b,hb⟩ := h.generators y (mem_univ _)
    obtain ⟨k,hk⟩ := (hb y huy).spans a (cyc_mono (subset_univ _) ha)
    obtain ⟨W,hw,hwy,e⟩ := bdy_neighborhood hk
    refine ⟨U ∩ W,?_,hu.inter hw,huy,hwy (mem_singleton y)⟩
    intro z hz hza
    have h' := bdy_mono (singleton_subset_iff.mpr hz.2) e
    have h0 := (hb z hz.1).free k (by
      have t := (Bdy (n+2) {z}).sub_mem hza h'
      rwa [sub_sub_cancel] at t)
    apply hy
    rw [h0,zero_smul,sub_zero] at hk
    exact hk
  have he := (show IsClopen S from ⟨by simpa using hc.isClosed_compl,ho⟩).eq_univ ⟨x,hx⟩
  intro y
  exact (show y ∈ S by rw [he]; exact mem_univ _)

omit [T2Space X] in
lemma represents_zsmul {a : Chain n X} {x : H n X} (ha : Represents a x) (k : ℤ) :
    Represents (k • a) (k • x) := by
  unfold Represents at *
  rw [map_zsmul,map_zsmul,ha]

theorem top_exists [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : Modeled (n+2) (univ : Set X)) : Nonempty (ℤ ≃+ H (n+2) X) := by
  obtain ⟨a,ha,gen⟩ := fundamental h isCompact_univ
  let z : Cycles (n+1) X := ⟨a,cyc_all.mp ha⟩
  let g := classOf (n+1) z
  have hg : Represents a g := represents_class z
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨AddEquiv.ofBijective (zmultiplesHom _ g) ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro k hk
    apply (gen x (mem_univ _)).free k
    exact bdy_mono (subset_univ _) (bdy_all.mpr ((represents_zsmul hg k).zero_iff.mp hk))
  intro y
  obtain ⟨b,hb⟩ := represented y
  obtain ⟨k,hk⟩ := (gen x (mem_univ _)).spans b
    (cyc_mono (subset_univ _) (cyc_all.mpr hb.cycle))
  have hy := hb.sub (represents_zsmul hg k)
  have hpt := top_vanish h (cyc_all.mpr hy.cycle) hk
  have he := bdy_of_points (a := b - k • a) isCompact_univ
    (fun L _ hl => Modeled.upper (n:=n+1) (fun p _ => h p (mem_univ p)) hl _
      (Nat.lt_succ_self _)) (fun y _ => hpt y)
  exact ⟨k,((hb.eq_iff (represents_zsmul hg k)).mpr (bdy_all.mp he)).symm⟩

def shell_top : ℤ ≃+ H 4 (Sphere 2 × Sphere 2) := by
  let := External.simplyConnected_sphere (n := 2) le_rfl
  let : SimplyConnectedSpace (Sphere 2 × Sphere 2) := External.ProductTube.simplyConnected_prod
  let := ChartedSpace.locallyPathConnectedSpace (Space 2) (Sphere 2)
  have h := modeled_charted (X := Sphere 2) 2
  exact (top_exists (n := 2) (h.prod h)).some

end TwoLink.Singular.Local
