module

public import TwoLink.External.MilnorClassify
public import TwoLink.External.MeridianCover

/-!
# Straightening a classifying map near the deleted link

Interpolate from the attaching loop to the original map in the radial
annulus from two to three. A second parameter makes the modification
homotopic to the original map on the whole complement.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Topology SurgerySpace
open scoped unitInterval

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}

def ramp (t : I) (r : ℝ) : I := max t (projIcc 0 1 zero_le_one (r-2))

lemma ramp_low {r : ℝ} (hr : r ≤ 2) : ramp 0 r = 0 := by
  rw [ramp,projIcc_of_le_left _ (sub_nonpos.mpr hr)]
  exact max_self _

lemma ramp_high (t : I) {r : ℝ} (hr : 3 ≤ r) : ramp t r = 1 := by
  rw [ramp,projIcc_of_right_le _ (by linarith : 1 ≤ r - 2)]
  exact max_eq_right (show t ≤ 1 from t.property.2)

lemma ramp_end (r : ℝ) : ramp 1 r = 1 := max_eq_left (projIcc 0 1 zero_le_one (r-2)).property.2

lemma polar_norm (q : Cylinder) : ‖(polar q).2‖ = q.1.2.val := by
  change ‖q.1.2.val • q.2.val‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos q.1.2.property,norm_eq_of_mem_sphere q.2,mul_one]

namespace Classifier

variable (D : Classifier T x)

def track (i : Fin m) : C(I × Cylinder,PrimeBase x) :=
  (D.deform i).some.toContinuousMap.comp
    ⟨fun z => (ramp z.1 z.2.1.2.val,z.2),by
      apply Continuous.prodMk _ continuous_snd
      exact continuous_fst.sup (continuous_projIcc.comp
        (continuous_snd.fst.snd.subtypeVal.sub continuous_const))⟩

lemma track_low (i : Fin m) (q : Cylinder) (h : ‖(polar q).2‖ ≤ 2) :
    D.track i (0,q) = D.a i q.2 := by
  rw [polar_norm] at h
  change (D.deform i).some (ramp 0 q.1.2.val,q) = _
  rw [ramp_low h]
  exact (D.deform i).some.apply_zero q

lemma track_end (i : Fin m) (q : Cylinder) (t : I) (h : 3 ≤ ‖(polar q).2‖ ∨ t = 1) :
    D.track i (t,q) = D.c (punctured T i q) := by
  rw [polar_norm] at h
  have he : ramp t q.1.2.val = 1 := h.elim (ramp_high t) (fun ht => ht ▸ ramp_end _)
  change (D.deform i).some (ramp t q.1.2.val,q) = _
  rw [he]
  exact (D.deform i).some.apply_one q

theorem straighten :
    ∃ g : C(L.Complement,PrimeBase x), g.Homotopic D.c ∧
      ∀ i q, ‖(polar q).2‖ ≤ 2 → g (punctured T i q) = D.a i q.2 := by
  let U := (Subtype.val : L.Complement → Sphere 4) ⁻¹' outside T 3
  have hu : IsOpen U := (open_outside T _).preimage continuous_subtypeVal
  let u : I × U → I × L.Complement := Prod.map id Subtype.val
  let v (i : Fin m) : I × Cylinder → I × L.Complement := Prod.map id (punctured T i)
  let f : C(I × U,PrimeBase x) := ⟨fun z => D.c z.2.val,D.c.continuous.comp continuous_snd.subtypeVal⟩
  have cov (z : I × L.Complement) : z ∈ range u ∨ ∃ i, z ∈ range (v i) := by
    rcases punctured_cover T 3 z.2 with h | ⟨i,q,hq⟩
    · exact .inl ⟨(z.1,⟨z.2,h⟩),rfl⟩
    exact .inr ⟨i,(z.1,q),Prod.ext rfl hq⟩
  have agree (a : I × U) (i : Fin m) (b : I × Cylinder) (e : u a = v i b) : f a = D.track i b := by
    have he : a.2.val = punctured T i b.2 := congrArg Prod.snd e
    have h : a.2.val.val ∈ outside T 3 := a.2.property
    rw [he] at h
    change D.c a.2.val = D.track i (b.1,b.2)
    rw [he,D.track_end _ _ _ (.inl ((out_iff T 3 i (polar b.2)).mp h).le)]
  obtain ⟨F,hf,hg⟩ := paste u v (IsOpenEmbedding.id.prodMap hu.isOpenEmbedding_subtypeVal)
    (fun i => IsOpenEmbedding.id.prodMap (punctured_open T i))
    (fun i j b c e => disjoint T i j (polar b.2) (polar c.2)
      (congrArg (fun z => z.2.val) e)) cov f D.track agree
  refine ⟨⟨fun y => F (0,y),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨⟨F,fun _ => rfl,?_⟩⟩,fun i q h => (hg i (0,q)).trans (D.track_low i q h)⟩
  intro y
  rcases punctured_cover T 3 y with h | ⟨i,q,rfl⟩
  · exact hf (1,⟨y,h⟩)
  exact (hg i (1,q)).trans (D.track_end i q 1 (.inr rfl))

end Classifier
end TwoLink.External.Meridian
