module

public import TwoLink.External.FibreSurgery
public import TwoLink.External.CurveTube

/-!
# Circle surgery preserves connectedness of a compact fibre

Follow a path towards the old core only until it enters the open
solid torus. Its initial segment transfers to the new domain, where
the entire inserted torus is path connected.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Site

open Set Function Topology Filter SurgerySpace
open scoped Topology unitInterval

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold

variable {B : FibreBody} (P : B.Site)

lemma to_insert (hc : PathConnectedSpace B.K) {x : B.X} (hx : x ∈ B.K)
    (ho : x ∈ P.t.old) : ∃ z, JoinedIn P.result.K (P.t.transfer x) (P.t.insert z) := by
  have h := (isPathConnected_iff_pathConnectedSpace.mpr hc).joinedIn x hx
    (P.t.core (pole 1)) (interior_subset (P.core_interior _))
  let γ := h.somePath
  let C := γ ⁻¹' range P.t.core
  have hC : IsCompact C := (P.t.core_compact.isClosed.preimage γ.continuous).isCompact
  obtain ⟨a,ha⟩ := hC.exists_isLeast ⟨1,by
    change γ 1 ∈ range P.t.core
    rw [γ.target]
    exact mem_range_self _⟩
  have ha₀ : (0:I) < a := by
    refine lt_of_le_of_ne (show (0:I) ≤ a from a.property.1) ?_
    intro he
    apply ho
    rw [← γ.source,he]
    exact ha.1
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,ha₀⟩
  have hm : γ a ∈ range P.t.map := by
    obtain ⟨u,hu⟩ := ha.1
    exact ⟨(u,0),hu⟩
  have ht : ∀ᶠ t in 𝓝[<] a, γ t ∈ range P.t.map := by
    exact (γ.continuous.continuousAt.eventually
      (P.t.emb.isOpen_range.eventually_mem hm)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨z,he⟩,ht⟩ := (ht.and self_mem_nhdsWithin).exists
  have hold (s : I) : γ (s*t) ∈ P.t.old := by
    have hst : s*t ≤ t := by
      change s.val * t.val ≤ t.val
      exact mul_le_of_le_one_left t.property.1 s.property.2
    intro h'
    exact (hst.trans_lt ht).not_ge (ha.2 h')
  have hn : z.2 ≠ 0 := P.t.map_mem_old.mp (by simpa [he] using hold 1)
  let f : I → P.result.X := fun s => P.t.transfer (γ (s*t))
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s =>
    ((P.t.transfer_continuous (hold s)).tendsto.comp γ.continuous.continuousAt.tendsto).comp
      (show ContinuousAt (fun u : I => u*t) s from
        (continuous_id.mul continuous_const).continuousAt).tendsto
  refine ⟨flip z,⟨⟨⟨f,hf⟩,?_,?_⟩,fun s => ?_⟩⟩
  · change P.t.transfer (γ (0*t)) = _
    rw [zero_mul,γ.source]
  · change P.t.transfer (γ (1*t)) = _
    rw [one_mul,← he,P.t.transfer_map hn]
  exact (P.t.transfer_mem P.mem (hold s)).mpr (h.somePath_mem _)

theorem connected (hc : PathConnectedSpace B.K) : PathConnectedSpace P.result.K := by
  have : PathConnectedSpace (Sphere 1) := Curve.connected_circle
  have h : IsPathConnected (range P.t.insert) := isPathConnected_range P.t.insert_open.continuous
  have hs : range P.t.insert ⊆ P.result.K := by
    rintro _ ⟨z,rfl⟩
    exact interior_subset (P.insert_int z)
  apply isPathConnected_iff_pathConnectedSpace.mp
  obtain ⟨y,hy⟩ := h.nonempty
  refine ⟨y,hs hy,fun x hx => ?_⟩
  rcases P.t.cover x with ⟨w,rfl⟩ | hj
  · obtain ⟨z,hz⟩ := P.to_insert hc ((P.keep_mem w).mp hx) w.property
    rw [P.t.transfer_val] at hz
    exact ((h.joinedIn _ hy _ (mem_range_self z)).mono hs).trans hz.symm
  exact (h.joinedIn _ hy _ hj).mono hs

end TwoLink.External.FibreBody.Site
