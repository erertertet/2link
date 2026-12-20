module

public import TwoLink.External.ThomPropagation

/-!
# Convex product charts around a codimension-two core

In a product of a convex set and a plane ball, the complement of the
zero section is path connected. Shrinking towards any point of the core
preserves this complement and sends it to an arbitrarily small open set.
The first factor may have boundary.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Topology Metric Set
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {O U V : Set Y}

theorem shrink_image {f : X → Y} (hf : IsEmbedding f) (H : C(I × X,X))
    (h₀ : ∀ x, H (0,x) = x) (h₁ : ∀ x, f (H (1,x)) ∈ V)
    (ho : ∀ t x, f x ∈ O → f (H (t,x)) ∈ O) : Shrinks (range f ∩ O) V := by
  let S := range f ∩ O
  let j (x : S) := hf.toHomeomorph.symm ⟨x.val,x.property.1⟩
  have hj : Continuous j :=
    hf.toHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
  have he (x : S) : f (j x) = x.val :=
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨x.val,x.property.1⟩)
  let F : C(I × S,S) := ⟨fun p => ⟨f (H (p.1,j p.2)),⟨mem_range_self _,
    ho _ _ (by rw [he]; exact p.2.property.2)⟩⟩,
    (hf.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (hj.comp continuous_snd)))).subtype_mk _⟩
  let g : C(S,S) := ⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g,⟨⟨F,fun x => ?_,fun x => rfl⟩⟩,fun x => h₁ (j x)⟩
  exact Subtype.ext (show f (H (0,j x)) = x.val by rw [h₀,he])

theorem punctured_ball {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : E 2) r ∩ {v | v ≠ 0}) := by
  have hp := (convex_Ioo (0 : ℝ) r).isPathConnected (nonempty_Ioo.mpr hr)
  have hs := isPathConnected_sphere (E := E 2)
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide))
    0 (show (0 : ℝ) ≤ 1 by norm_num)
  let f := fun z : ℝ × E 2 => z.1 • z.2
  suffices h : f '' (Ioo 0 r ×ˢ sphere (0 : E 2) 1) = ball 0 r ∩ {v | v ≠ 0} by
    rw [← h]
    exact (hp.prod hs).image (continuous_fst.smul continuous_snd)
  ext v
  constructor
  · rintro ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
    have hw' : ‖w‖ = 1 := by simpa using hw
    change t • w ∈ ball (0 : E 2) r ∧ t • w ≠ 0
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hw',mul_one]
    exact ⟨ht.2,smul_ne_zero ht.1.ne' (norm_ne_zero_iff.mp (hw' ▸ one_ne_zero))⟩
  · rintro ⟨hv,hv'⟩
    have hpos := norm_pos_iff.mpr (show v ≠ 0 from hv')
    refine ⟨(‖v‖,‖v‖⁻¹ • v),⟨⟨hpos,by simpa using hv⟩,?_⟩,?_⟩
    · change ‖v‖⁻¹ • v ∈ sphere (0 : E 2) 1
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

structure Box (O : Set Y) (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] where
  D : Set (M × E 2)
  convex : Convex ℝ D
  nonempty : D.Nonempty
  punctured : IsPathConnected {x | x ∈ D ∧ x.2 ≠ 0}
  map : D → Y
  embedding : IsOpenEmbedding map
  outside : ∀ p, map p ∈ O ↔ p.val.2 ≠ 0

namespace Box

def product {S : Set M} (hs : Convex ℝ S) (hne : S.Nonempty) {r : ℝ} (hr : 0 < r)
    {f : ↥(S ×ˢ ball (0 : E 2) r) → Y} (hf : IsOpenEmbedding f)
    (ho : ∀ p, f p ∈ O ↔ p.val.2 ≠ 0) : Box O M where
  D := S ×ˢ ball 0 r
  convex := hs.prod (convex_ball _ _)
  nonempty := hne.prod (nonempty_ball.mpr hr)
  punctured := by
    convert (hs.isPathConnected hne).prod (punctured_ball hr) using 1
    ext
    exact and_assoc
  map := f
  embedding := hf
  outside := ho

variable (B : Box O M)

theorem contractible : ContractibleSpace (range B.map) := by
  have := B.convex.contractibleSpace B.nonempty
  exact B.embedding.isEmbedding.toHomeomorph.symm.contractibleSpace

theorem connected : IsPathConnected (range B.map ∩ O) := by
  let T : Set B.D := {x | x.val.2 ≠ 0}
  have ht : IsPathConnected T := by
    apply IsInducing.subtypeVal.isPathConnected_iff.mpr
    rw [show Subtype.val '' T = {x | x ∈ B.D ∧ x.2 ≠ 0} by
      ext x
      exact ⟨by rintro ⟨p,hp,rfl⟩; exact ⟨p.property,hp⟩,
        fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩]
    exact B.punctured
  rw [show range B.map ∩ O = B.map '' T by
    ext x
    constructor
    · rintro ⟨⟨p,rfl⟩,hp⟩
      exact ⟨p,(B.outside p).mp hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨mem_range_self _,(B.outside p).mpr hp⟩]
  exact ht.image B.embedding.continuous

theorem shrink (z : Y) (hz : z ∈ range B.map) (hn : z ∉ O)
    (W : Set Y) (hw : IsOpen W) (hz' : z ∈ W) : Shrinks (range B.map ∩ O) W := by
  obtain ⟨a,rfl⟩ := hz
  have ha : a.val.2 = 0 := not_ne_iff.mp ((B.outside a).not.mp hn)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp ((hw.preimage B.embedding.continuous).mem_nhds hz')
  let q (p : B.D) := ε / (dist p a + ε)
  have hq (p : B.D) : 0 < q p ∧ q p ≤ 1 := by
    have ha : 0 < dist p a + ε := by positivity
    exact ⟨div_pos hε ha,(div_le_one ha).mpr (le_add_of_nonneg_left dist_nonneg)⟩
  have cq : Continuous q := continuous_const.div
    ((continuous_id.dist continuous_const).add continuous_const) (fun x => by
      change dist x a + ε ≠ 0
      positivity)
  let l (t : I) (p : B.D) := 1 - t.val + t.val * q p
  have hl (t : I) (p : B.D) : 0 < l t p ∧ l t p ≤ 1 := by
    unfold l
    obtain ⟨h₁,h₂⟩ := hq p
    constructor <;> nlinarith [t.property.1,t.property.2]
  have cl : Continuous (fun x : I × B.D => l x.1 x.2) := by unfold l; fun_prop
  let H : C(I × B.D,B.D) := ⟨fun x =>
    ⟨(1 - l x.1 x.2) • a.val + l x.1 x.2 • x.2.val,
      B.convex a.property x.2.property (sub_nonneg.mpr (hl _ _).2)
        (hl _ _).1.le (sub_add_cancel _ _)⟩,
    (((continuous_const.sub cl).smul continuous_const).add
      (cl.smul continuous_snd.subtypeVal)).subtype_mk _⟩
  apply shrink_image B.embedding.isEmbedding H
  · intro x
    apply Subtype.ext
    simp [H,l]
  · intro x
    apply hε'
    rw [mem_ball,Subtype.dist_eq,dist_eq_norm]
    change ‖(1 - l 1 x) • a.val + l 1 x • x.val - a.val‖ < ε
    rw [show l 1 x = q x by simp [l],show (1 - q x) • a.val + q x • x.val - a.val =
      q x • (x.val - a.val) by rw [sub_smul,one_smul,smul_sub]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (hq x).1,← dist_eq_norm,← Subtype.dist_eq]
    have hpos : 0 < dist x a + ε := by positivity
    unfold q
    rw [div_mul_eq_mul_div,(div_lt_iff₀ hpos)]
    nlinarith
  · intro t x hx
    apply (B.outside _).mpr
    change ((1 - l t x) • a.val + l t x • x.val).2 ≠ 0
    rw [Prod.snd_add,Prod.smul_snd,Prod.smul_snd,ha,smul_zero,zero_add]
    exact smul_ne_zero (hl t x).1.ne' ((B.outside x).mp hx)

theorem patch {z : Y} (hz : z ∈ range B.map) : Patch O z :=
  ⟨_,B.embedding.isOpen_range,hz,B.contractible,B.connected,B.shrink⟩

end Box

end TwoLink.External.Thom
