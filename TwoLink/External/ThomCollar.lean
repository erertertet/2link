module

public import TwoLink.External.ThomDisk

/-!
# The incoming complement of a collared disk family

The intersection of the open exterior with the incoming end is
precisely the incoming link exterior. Locally the same statement
holds for nearby nonnegative collar parameters.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Set Topology Metric Filter Ambient

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X]
    {m : ℕ} {L : Ambient.Link X m} {V : Cobordism X} (F : V.Filling L)

theorem incoming_embedding (V : Cobordism X) : IsEmbedding V.incoming.endMap := by
  have h : IsEmbedding (fun x : X => (x,(0 : ℝ))) :=
    IsEmbedding.of_comp (g := Prod.fst) (continuous_id.prodMk continuous_const)
      continuous_fst IsEmbedding.id
  exact IsEmbedding.subtypeVal.of_comp_iff.mp (V.incoming.smooth.isEmbedding.comp h)

theorem bottom_embedding : IsEmbedding F.bottom :=
  IsEmbedding.subtypeVal.of_comp_iff.mp ((incoming_embedding V).comp IsEmbedding.subtypeVal)

theorem incoming_overlap :
    range V.incoming.endMap ∩ range F.inclusion = range (F.inclusion.comp F.bottom) := by
  ext p
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
    have hx : x ∈ L.carrierᶜ := by
      intro h
      obtain ⟨i,u,rfl⟩ := mem_iUnion.mp h
      apply y.property i u.val (sphere_subset_closedBall u.property)
      exact (F.boundary i u).trans (congrArg Subtype.val hy).symm
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.val,rfl⟩,⟨F.bottom x,rfl⟩⟩

theorem incoming_time (V : Cobordism X) (p : X × ℝ) (h : V.incoming.c p ∈ V.region) :
    (⟨V.incoming.c p,h⟩ : V.Space) ∈ range V.incoming.endMap ↔ p.2 = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    have he : V.incoming.c (x,0) = V.incoming.c p := congrArg Subtype.val hx
    exact congrArg Prod.snd (V.incoming.smooth.isEmbedding.injective he).symm
  · rintro hp
    exact ⟨p.1,Subtype.ext (congrArg V.incoming.c (Prod.ext rfl hp.symm))⟩

theorem sphere_scale (x : Sphere 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x.val ∈ closedBall (0 : E 3) 1 := by
  have hx : ‖x.val‖ = 1 := by simp
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hx,mul_one]
  exact ht.2

theorem collar_off (i : Fin m) (x : Sphere 2) :
    ∀ᶠ p in 𝓝 (L.sphere i x,(0 : ℝ)), 0 ≤ p.2 →
      (V.incoming.c p ∈ GP.clear F ↔ p.1 ∈ L.carrierᶜ) := by
  obtain ⟨a,ha,ha',hc⟩ := F.collar
  have hx : ‖x.val‖ = 1 := by simp
  have hu : ∀ᶠ u in 𝓝 x.val, a < ‖u‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (by change a < ‖x.val‖; rwa [hx]))
  have hl := local_disk F (i := i) (sphere_subset_closedBall x.property) hu
  rw [F.boundary] at hl
  have ht : ∀ᶠ p in 𝓝 (L.sphere i x,(0 : ℝ)), p.2 < 1 - a :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds (by dsimp; linarith))
  filter_upwards [(GP.collar_open V.incoming).continuous.continuousAt.eventually hl,ht]
    with p hp hpt
  intro hn
  constructor
  · intro h hmem
    obtain ⟨j,z,hz⟩ := mem_iUnion.mp hmem
    apply (GP.outside_iff F).mp h j _ (sphere_scale z (t := 1 - p.2) ⟨by linarith,by linarith⟩)
    rw [hc j z (1-p.2) ⟨by linarith,by linarith⟩,hz,sub_sub_cancel]
  · intro h
    by_contra hy
    obtain ⟨u,hu,hr,he⟩ := hp hy
    have hr' : 0 < ‖u‖ := ha.trans hr
    have hu' : ‖u‖ ≤ 1 := by simpa using hu
    let z : Sphere 2 := ⟨‖u‖⁻¹ • u, by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),
        inv_mul_cancel₀ hr'.ne']⟩
    have hz : ‖u‖ • z.val = u := by
      change ‖u‖ • (‖u‖⁻¹ • u) = u
      rw [smul_smul,mul_inv_cancel₀ hr'.ne',one_smul]
    have hd := hc i z ‖u‖ ⟨hr.le,hu'⟩
    rw [hz,he] at hd
    exact h (mem_iUnion.mpr ⟨i,z,congrArg Prod.fst
      (V.incoming.smooth.isEmbedding.injective hd.symm)⟩)

end TwoLink.External.Thom
