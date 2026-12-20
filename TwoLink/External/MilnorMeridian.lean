module

public import TwoLink.External.MilnorGauge
public import TwoLink.External.SurgeryLoop
public import TwoLink.External.Complement

/-!
# Geometric meridians

The normal generators must correspond to the actual attaching circles.
Use polar coordinates in the punctured tube and test the kernel of an
arbitrary representation on one turn of the circle factor. The remaining
factor, a sphere times a positive radius, is simply connected.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Topology SurgerySpace Milnor
open FundamentalGroup
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X A B P : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  [Group P] {x : X}

lemma kills_product [SimplyConnectedSpace A] [PathConnectedSpace B]
    (φ : FundamentalGroup X x →* P) (f : C(A × B,X)) (a : A) :
    Kills φ (f.comp (fiber a)) ↔ Kills φ f := by
  refine ⟨fun h => ?_,fun h => h.precomp _⟩
  rintro ⟨u,b⟩ q v
  let p := PathConnectedSpace.somePath (u,b) (a,b)
  have ht : Kills φ f := by
    apply Kills.of_point (a,b) ((p.symm.map f.continuous).trans q)
    intro w
    rcases w with ⟨⟨w⟩⟩
    have e := Path.Homotopic.Quotient.eq.mpr ((freeze a b w).map f)
    change φ (carry _ (fromPath (pathClass (w.map f.continuous)))) = 1
    rw [e]
    exact h b _ (fromPath (pathClass (w.map continuous_snd)))
  exact ht (u,b) q v

def meridian (f : C(Sphere 1,X)) (p : Path (f (Winding.circle Winding.base)) x) :
    FundamentalGroup X x :=
  carry p (FundamentalGroup.map (f.comp Winding.circle.toContinuousMap) Winding.base Winding.gen)

theorem test (f : C(Sphere 1,X)) (p : Path (f (Winding.circle Winding.base)) x) :
    RepresentsLoop f (meridian f p) := by
  intro G _ φ
  let u := f.comp Winding.circle.toContinuousMap
  refine ⟨fun h => h.precomp Winding.circle.toContinuousMap Winding.base p Winding.gen,fun h => ?_⟩
  have hu : Kills φ u := by
    apply Kills.of_point Winding.base p
    intro v
    rw [Winding.gen_power v,map_zpow,map_zpow,map_zpow]
    change φ (meridian f p) ^ _ = 1
    rw [h,one_zpow]
  have he : u.comp Winding.circle.symm.toContinuousMap = f :=
    ContinuousMap.ext fun y => congrArg f (Winding.circle.apply_symm_apply y)
  rw [← he]
  exact hu.precomp _

abbrev Axis := Sphere 2 × ↥(Ioi (0:ℝ))
abbrev Cylinder := Axis × Sphere 1

theorem simple_axis : SimplyConnectedSpace Axis := by
  have := simplyConnected_sphere (n := 2) le_rfl
  have : ContractibleSpace ↥(Ioi (0:ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0:ℝ)).contractibleSpace ⟨1,zero_lt_one⟩
  exact ProductTube.simplyConnected_prod

def origin : Axis := (pole 2,⟨1,zero_lt_one⟩)

def polar : C(Cylinder,ProductTube.Tube) :=
  ⟨fun z => (z.1.1,z.1.2.val • z.2.val),by fun_prop⟩

theorem polar_open : IsOpenEmbedding polar :=
  (IsOpenEmbedding.id.prodMap
    ((isOpen_compl_singleton (x := (0 : E 2))).isOpenEmbedding_subtypeVal.comp
      ((homeomorphUnitSphereProd (E 2)).symm.isOpenEmbedding.comp
        (Homeomorph.prodComm _ _).isOpenEmbedding))).comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding

theorem polar_ne (z : Cylinder) : (polar z).2 ≠ 0 :=
  smul_ne_zero (ne_of_gt z.1.2.property)
    (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere z.2]; exact one_ne_zero))

def coords (b : ProductTube.Tube) (h : b.2 ≠ 0) : Cylinder :=
  ((b.1,⟨‖b.2‖,norm_pos_iff.mpr h⟩),unit b.2)

theorem polar_coords (b : ProductTube.Tube) (h : b.2 ≠ 0) : polar (coords b h) = b := by
  refine Prod.ext rfl ?_
  change ‖b.2‖ • (unit b.2 : E 2) = b.2
  rw [unit_val h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem polar_range (b : ProductTube.Tube) : b ∈ range polar ↔ b.2 ≠ 0 :=
  ⟨fun ⟨z,h⟩ => h ▸ polar_ne z,fun h => ⟨_,polar_coords b h⟩⟩

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L)

def punctured (i : Fin m) : C(Cylinder,L.Complement) :=
  ⟨fun z => ⟨T.tubeMap i (polar z),(T.off_link _ _).mpr (polar_ne z)⟩,
    ((T.tubeMap i).continuous.comp polar.continuous).subtype_mk _⟩

def circle (i : Fin m) : C(Sphere 1,L.Complement) := (punctured T i).comp (fiber origin)

theorem normal [PathConnectedSpace L.Complement] (x : L.Complement) :
    ∃ μ : Fin m → L.LinkGroup x, Subgroup.normalClosure (range μ) = ⊤ ∧
      ∀ i, RepresentsLoop (circle T i) (μ i) := by
  have := simplyConnected_sphere (n := 4) (by decide)
  have := ProductTube.simplyConnected_tube
  have := simple_axis
  have := Winding.circle.pathConnectedSpace
  let b := Winding.circle Winding.base
  let p (i : Fin m) := PathConnectedSpace.somePath (circle T i b) x
  let μ (i : Fin m) := meridian (circle T i) (p i)
  have ht (i : Fin m) : RepresentsLoop (circle T i) (μ i) := test _ _
  let N := Subgroup.normalClosure (range μ)
  let φ := QuotientGroup.mk' N
  let u : C(L.Complement,Sphere 4) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hφ (i : Fin m) : Kills φ (punctured T i) := by
    apply (kills_product φ _ origin).mp
    apply (ht i φ).mpr
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_range_self i))
  obtain ⟨ψ,hψ⟩ := vanKampenExtension _ _ _ _ _ u T.tubeMap polar (punctured T)
    (isOpen_complement L).isOpenEmbedding_subtypeVal T.tubeOpen polar_open (fun _ _ => rfl)
    (fun i z => by rw [polar_range,← ProductTube.punctured_range];exact T.tubeRange i z)
    T.tubeDisjoint (fun y => (T.tubeCover y).imp_left fun h => ⟨⟨y,h⟩,rfl⟩)
    x (origin,b) p _ φ (fun i => hφ i _ _)
  refine ⟨μ, Subgroup.eq_top_iff' N |>.mpr ?_,ht⟩
  intro z
  apply (QuotientGroup.eq_one_iff _).mp
  change φ z = 1
  rw [hψ,MonoidHom.comp_apply,Subsingleton.elim (FundamentalGroup.map u x z) 1,map_one]

end TwoLink.External.Meridian
