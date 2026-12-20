module

public import TwoLink.External.MeridianDeform
public import TwoLink.External.SurgeryGroup

/-!
# The open punctured attaching disk

The punctured disk retracts onto its circle of radius one half. Its
map into the original punctured attachment is homotopic to radial
projection followed by the given attaching loop.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Metric Topology Function SurgerySpace
open scoped unitInterval

theorem connected_of_equiv {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [PathConnectedSpace Z] (e : ContinuousMap.HomotopyEquiv X Z) : PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  refine ⟨Nonempty.map e.invFun PathConnectedSpace.nonempty,fun x y => ?_⟩
  have h := (PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous
  exact ⟨(H.evalAt x).symm.trans (h.somePath.trans (H.evalAt y))⟩

abbrev Ring := {z : Punctured // ‖z.val‖ < 1}

def forget : C(Ring,Punctured) := ⟨Subtype.val,continuous_subtypeVal⟩

def inner : C(Ring,Interior) :=
  ⟨fun z => ⟨z.val.val,by rw [mem_ball,dist_zero_right]; exact z.property⟩,
    continuous_subtypeVal.subtypeVal.subtype_mk (fun z : Ring =>
      by rw [mem_ball,dist_zero_right]; exact z.property)⟩

theorem inner_emb : IsEmbedding inner := by
  apply IsEmbedding.of_comp inner.continuous continuous_subtypeVal
  change IsEmbedding ((Subtype.val : Punctured → Plane) ∘ (Subtype.val : Ring → Punctured))
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

def angle : C(Ring,Sphere 1) := direction.comp forget

def half : C(Sphere 1,Ring) := by
  let f (x : Sphere 1) := (1/2:ℝ) • x.val
  have hn (x) : ‖f x‖ = 1/2 := by
    rw [show f x = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
      norm_eq_of_mem_sphere x,mul_one]
  have hf : Continuous f := by unfold f; fun_prop
  let g : C(Sphere 1,Punctured) :=
    ⟨_,hf.subtype_mk (fun x => norm_pos_iff.mp (by rw [hn]; norm_num))⟩
  exact ⟨_,g.continuous.subtype_mk (fun x => (hn x).trans_lt (by norm_num))⟩

lemma angle_half (x) : angle (half x) = x :=
  unit_smul x (by norm_num : (0:ℝ) < 1/2)

theorem radius_inner (z : Ring) (t : I) : radius (1/2) z.val t < 1 := by
  have h := z.property
  have hu := t.property.2
  have hl := t.property.1
  unfold radius
  rcases hu.eq_or_lt with he|he
  · rw [he]; norm_num
  nlinarith [mul_lt_mul_of_pos_left h (sub_pos.mpr he)]

def contractRing : ContinuousMap.Homotopy (.id Ring) (half.comp angle) := by
  have h : (0:ℝ) < 1/2 := by norm_num
  let run : C(I × Ring,Punctured) :=
    (ray h).comp ⟨fun p => (p.2.val,p.1),continuous_snd.subtypeVal.prodMk continuous_fst⟩
  have hm (p : I × Ring) : ‖(run p).val‖ < 1 :=
    (ray_norm h p.2.val p.1).trans_lt (radius_inner p.2 p.1)
  refine ⟨⟨_,run.continuous.subtype_mk hm⟩,fun z => Subtype.ext (ray_zero h z.val),
    fun z => Subtype.ext (Subtype.ext (ray_one h z.val))⟩

def ringEquiv : ContinuousMap.HomotopyEquiv Ring (Sphere 1) where
  toFun := angle
  invFun := half
  left_inv := ⟨contractRing.symm⟩
  right_inv := by
    rw [show angle.comp half = .id _ from ContinuousMap.ext angle_half]

theorem ring_connected : PathConnectedSpace Ring := by
  have := sphere_connected (p := 1) le_rfl
  exact connected_of_equiv ringEquiv

theorem interior_contractible : ContractibleSpace Interior :=
  (convex_ball (0 : Plane) 1).contractibleSpace ⟨0,mem_ball_self zero_lt_one⟩

variable {B : Type} [TopologicalSpace B] {m : ℕ} (a : Fin m → C(Sphere 1,B))

def traceRing (i : Fin m) : C(Ring,Off a) := (liftDisk a i).comp forget

theorem trace_homotopy (i : Fin m) : (traceRing a i).Homotopic
    (((liftBase a).comp (a i)).comp angle) := by
  have he : ((liftBase a).comp (retract a)).comp (traceRing a i) =
      ((liftBase a).comp (a i)).comp angle :=
    ContinuousMap.ext fun z => congrArg (liftBase a) (project_disk a i z.val.val)
  rw [← he]
  exact ⟨(deformation a).compContinuousMap (traceRing a i)⟩

end TwoLink.External.MeridianAttach
