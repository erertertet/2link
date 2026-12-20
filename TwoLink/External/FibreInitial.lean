module

public import TwoLink.External.FibreBody

/-!
# The actual three-dimensional domains of the regular fibres

Take the part of each regular level in the closed ball. Its frontier
is exactly the prescribed sphere and it has the original radial collar
in the framed cobordism.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace

open Set Function Filter Topology Metric Manifold SurgerySpace MeridianAttach
open scoped Topology Manifold ContDiff Classical

variable {m : ℕ} {L : TwoLink m} (M : Trace L) (i : Fin m)

def part : Set (M.P i).Space := {x | ‖x.val‖ ≤ 1}

lemma part_compact : IsCompact (M.part i) := by
  apply (M.P i).incl_embedding.isCompact_iff.mpr
  convert M.compact i using 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,mem_closedBall_zero_iff.mpr hx⟩
  exact fun h => ⟨⟨z,h.1⟩,mem_closedBall_zero_iff.mp h.2,rfl⟩

def ray (z : Sphere 2 × ℝ) : E 5 := (1-z.2) • (L.component i z.1).val

lemma ray_smooth : ContMDiff RimModel (𝓡 5) ∞ (ray (L := L) i) := by
  have : Fact (Module.finrank ℝ (E (4+1)) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_const.sub contMDiff_snd).smul
    ((contMDiff_coe_sphere (E := E (4+1)) (n := 4)).comp
      ((L.smoothEmbedding i).contMDiff.comp contMDiff_fst))

lemma ray_norm (z : Sphere 2 × ℝ) (hz : |z.2| < 1/10) : ‖ray (L := L) i z‖ = 1-z.2 := by
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [(abs_lt.mp hz).2] : 0 < 1-z.2),
    norm_eq_of_mem_sphere,mul_one]

lemma ray_mem (z : Sphere 2 × ℝ) (hz : |z.2| < 1/10) :
    ray (L := L) i z ∈ (M.P i).locus := by
  have h := (abs_lt.mp hz).2
  apply (M.radial i (by rw [ray_norm i z hz];linarith)).mpr
  exact ⟨z.1,unit_smul _ (by linarith : 0 < 1-z.2)⟩

def collarMap (z : Sphere 2 × ℝ) : (M.P i).Space :=
  if h : |z.2| < 1/10 then ⟨_,M.ray_mem i z h⟩ else (M.level_nonempty i).some

lemma collar_val {z : Sphere 2 × ℝ} (hz : |z.2| < 1/10) :
    (M.collarMap i z).val = ray (L := L) i z := by rw [collarMap,dite_eq_left hz]

lemma collar_zero (x : Sphere 2) : (M.collarMap i (x,0)).val = (L.component i x).val := by
  rw [M.collar_val i (by norm_num),ray,sub_zero,one_smul]

lemma short : ∀ᶠ t in 𝓝 (0:ℝ), |t| < 1/10 :=
  (continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/10)))

lemma collar_smooth (x : Sphere 2) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContMDiffAt RimModel (𝓡 3) ∞ (M.collarMap i) z := by
  have h : ∀ᶠ z in 𝓝 (x,(0:ℝ)), |z.2| < 1/10 := by
    have ht : Tendsto Prod.snd (𝓝 (x,(0:ℝ))) (𝓝 0) := continuous_snd.continuousAt
    exact ht.eventually short
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  exact (M.P i).lift_smooth (((ray_smooth (L := L) i) z).congr_of_eventuallyEq
    (hz.mono fun _ h => M.collar_val i h))

lemma collar_part : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, M.collarMap i (x,t) ∈ M.part i ↔ 0 ≤ t := by
  filter_upwards [short] with t ht x
  change ‖(M.collarMap i (x,t)).val‖ ≤ 1 ↔ _
  rw [M.collar_val i ht,ray_norm i _ ht]
  simp

lemma part_frontier :
    frontier (M.part i) = range (fun x => M.collarMap i (x,0)) := by
  ext p
  constructor
  · intro hp
    have hk := (M.part_compact i).isClosed
    have he : ‖p.val‖ = 1 := by
      apply (show ‖p.val‖ ≤ 1 from (hk.closure_eq ▸ hp.1 : p ∈ M.part i)).eq_of_not_lt
      intro h
      exact hp.2 (mem_interior_iff_mem_nhds.mpr
        (continuous_subtypeVal.norm.continuousAt (ge_mem_nhds h)))
    let y : Sphere 4 := ⟨p.val,mem_sphere.mpr (by rw [dist_zero_right]; exact he)⟩
    obtain ⟨x,hx⟩ := (M.boundary i y).mp p.property
    exact ⟨x,Subtype.ext ((M.collar_zero i x).trans (congrArg Subtype.val hx))⟩
  rintro ⟨x,rfl⟩
  refine ⟨subset_closure (((M.collar_part i).self_of_nhds x).mpr le_rfl),?_⟩
  intro hi
  have hc := ((M.collar_smooth i x).self_of_nhds.continuousAt.comp (x := (0:ℝ))
    (continuous_const.prodMk continuous_id).continuousAt)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t := by
    filter_upwards [M.collar_part i,hc (mem_interior_iff_mem_nhds.mp hi)] with t ht ht'
    exact (ht x).mp ht'
  have hl : ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hl.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ht.not_ge ht'

lemma part_interior {x : (M.P i).Space} (hx : x ∈ interior (M.part i)) :
    ‖x.val‖ < 1 := by
  have hh : ‖x.val‖ ≤ 1 := interior_subset hx
  refine hh.lt_of_ne fun he => ?_
  let y : Sphere 4 := ⟨x.val,mem_sphere.mpr (by rw [dist_zero_right]; exact he)⟩
  obtain ⟨u,hu⟩ := (M.boundary i y).mp x.property
  have hf : x ∈ frontier (M.part i) := by
    rw [M.part_frontier]
    exact ⟨u,Subtype.ext ((M.collar_zero i u).trans (congrArg Subtype.val hu))⟩
  exact hf.2 hx

def body : FibreBody where
  X := (M.P i).Space
  hausdorff := inferInstance
  countable := inferInstance
  manifold := inferInstance
  K := M.part i
  compact := M.part_compact i
  c := M.collarMap i
  smooth := M.collar_smooth i
  boundary := M.part_frontier i
  side := M.collar_part i

namespace Hole

variable {M} (D : M.Hole)

lemma zero_region {z : E 5} (hz : z ∈ (M.P i).locus) : z ∈ D.H.region ↔ ‖z‖ ≤ 1 :=
  D.region_iff (by simpa using D.pos.le : ‖(0:E 2)‖ ≤ D.radius) ((M.fibre i _).mp hz)

def sheet : D.state.Sheet i (M.body i) where
  e := (M.P i).incl
  smooth _ _ := Eventually.of_forall (M.P i).incl_smooth
  immersion x _ := (M.P i).incl_injective x
  inj := (M.P i).incl_embedding.injective.injOn
  image := by
    ext z
    rw [D.fibre]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(D.zero_region i x.property).mpr hx,x.property⟩
    exact fun h => ⟨⟨z,h.2⟩,(D.zero_region i h.2).mp h.1,rfl⟩
  interior := by
    intro x hx
    exact (D.interior_iff (by simpa using D.pos.le : ‖(0:E 2)‖ ≤ D.radius)
      ((M.fibre i _).mp x.property)).mpr (M.part_interior i hx)
  rim := by
    filter_upwards [short] with t ht x
    exact (M.collar_val i (z := (x,t)) ht).trans (D.H.incoming_eq _ ht.le).symm

end Hole

structure Family (M : Trace L) where
  S : M.State
  regular : S.Regular
  B : Fin m → FibreBody
  A : ∀ i, S.Sheet i (B i)

def Hole.family {M : Trace L} (D : M.Hole) : Family M :=
  ⟨D.state,D.regular,M.body,fun i => D.sheet i⟩

theorem family (hm : 2 ≤ m) (L : TwoLink m) : ∃ M : Trace L, Nonempty M.Family := by
  obtain ⟨M⟩ := trace hm L
  obtain ⟨D⟩ := M.hole
  exact ⟨M,⟨D.family⟩⟩

end TwoLink.External.Meridian.Trace
