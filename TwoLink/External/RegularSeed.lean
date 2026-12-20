module

public import TwoLink.External.RegularFrame

/-!
# A transverse extension matching prescribed coordinates

The prescribed coordinates need only be defined smoothly near the
specified closed part of the level. Subtracting the value at zero
makes the center agree even off the level. The affine condition on
the normal derivative survives interpolation with the normal frame.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel

open scoped ContDiff Topology
open Function Set Filter

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (P : RegularLevel A B D) {C : A × B → A} {K J : Set A}

def prescribed (C : A × B → A) : Set A :=
  {x | (∀ᶠ q in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ C q) ∧
    (∀ᶠ q in 𝓝 (x,(0 : B)), q.1 ∈ P.locus → P.g (C q) = q.2) ∧
    ∀ᶠ y in 𝓝 x, y ∈ P.locus → C (y,0) = y}

theorem prescribed_open (C : A × B → A) : IsOpen (P.prescribed C) := by
  have hc : Continuous (fun y : A => (y,(0 : B))) := continuous_id.prodMk continuous_const
  exact (isOpen_setOfPred_eventually_nhds.preimage hc).inter
    ((isOpen_setOfPred_eventually_nhds.preimage hc).inter isOpen_setOfPred_eventually_nhds)

lemma prescribed_vertical {x : A} (hx : x ∈ P.locus) (hc : x ∈ P.prescribed C) :
    DifferentiableAt ℝ (fun z => C (x,z)) 0 ∧
      ∀ v, fderiv ℝ P.g x (fderiv ℝ (fun z => C (x,z)) 0 v) = v := by
  have hd : DifferentiableAt ℝ (fun z => C (x,z)) 0 :=
    (hc.1.self_of_nhds.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  refine ⟨hd,?_⟩
  have he : P.g ∘ (fun z => C (x,z)) =ᶠ[𝓝 0] id := by
    have ht : Tendsto (Prod.mk x) (𝓝 (0 : B)) (𝓝 (x,(0 : B))) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually hc.2.1] with z hz using hz hx
  have h0 := hc.2.2.self_of_nhds hx
  have hf : DifferentiableAt ℝ P.g (C (x,0)) := by
    rw [h0]
    exact (P.smooth_at hx).differentiableAt (by simp)
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := fun z => C (x,z)) _ hf hd,h0,fderiv_id] at h
  exact fun v => DFunLike.congr_fun h v

structure Seed (K : Set A) where
  map : A × B → A
  center : ∀ y, map (y,0) = y
  smooth : ∀ x ∈ K, ∀ᶠ q in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ map q
  normal : ∀ x ∈ K, ∀ v, fderiv ℝ P.g x (fderiv ℝ (fun z => map (x,z)) 0 v) = v

def blend (C : A × B → A) (q : A → B →L[ℝ] A) (b : A → ℝ) (p : A × B) :=
  p.1 + q p.1 p.2 + b p.1 • ((C p - C (p.1,0)) - q p.1 p.2)

lemma blend_center (C : A × B → A) (q : A → B →L[ℝ] A) (b : A → ℝ) (x : A) :
    blend C q b (x,0) = x := by simp [blend]

lemma blend_smooth {q : A → B →L[ℝ] A} {b : A → ℝ} (hq : ContDiff ℝ ∞ q)
    (hb : ContDiff ℝ ∞ b) {x : A} (hc : ∀ᶠ z in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ C z) :
    ∀ᶠ z in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ (blend C q b) z := by
  have ht : Tendsto (fun p : A × B => (p.1,(0 : B))) (𝓝 (x,(0 : B))) (𝓝 (x,(0 : B))) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  filter_upwards [hc,ht.eventually hc] with z hz hz'
  have hd := (hq.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd
  exact (contDiffAt_fst.add hd).add ((hb.contDiffAt.comp z contDiffAt_fst).smul
    ((hz.sub (hz'.comp z (contDiffAt_fst.prodMk contDiffAt_const))).sub hd))

lemma blend_vertical {q : A → B →L[ℝ] A} {b : A → ℝ} {x : A} (hx : x ∈ P.locus)
    (hq : ∀ v, fderiv ℝ P.g x (q x v) = v) (hc : b x = 0 ∨ x ∈ P.prescribed C) (v : B) :
    fderiv ℝ P.g x (fderiv ℝ (fun z => blend C q b (x,z)) 0 v) = v := by
  have hd : HasFDerivAt (fun z => x + q x z) (q x) 0 :=
    (q x).hasFDerivAt.const_add x
  rcases hc with hz | hc
  · have he : (fun z => blend C q b (x,z)) = fun z => x + q x z := by
      funext z
      simp [blend,hz]
    rw [he,hd.fderiv,hq]
  obtain ⟨hC,hC'⟩ := P.prescribed_vertical hx hc
  have h := hd.add (((hC.hasFDerivAt.sub_const (C (x,0))).sub
    (q x).hasFDerivAt).const_smul (b x))
  rw [show fderiv ℝ (fun z => blend C q b (x,z)) 0 = _ from h.fderiv]
  change fderiv ℝ P.g x (q x v + b x • (fderiv ℝ (fun z => C (x,z)) 0 v - q x v)) = v
  rw [map_add,map_smul,map_sub,hq,hC',sub_self,smul_zero,add_zero]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]

theorem seed (hk : IsCompact K) (hs : K ⊆ P.locus) (hj : IsCompact J)
    (hc : J ⊆ P.prescribed C) :
    ∃ T : P.Seed K, ∀ x ∈ J, ∀ᶠ z in 𝓝 (x,(0 : B)), z.1 ∈ P.locus → T.map z = C z := by
  obtain ⟨q,hq,hq'⟩ := P.normal_frame hk hs
  obtain ⟨L,b,hl,hlc,hb,h1,h0,_⟩ := RelativeSmooth.cutoff hj (P.prescribed_open C) hc
  have hd (x : A) (_hx : x ∈ K) :
      ∀ᶠ z in 𝓝 (x,(0 : B)), ContDiffAt ℝ ∞ (blend C q b) z := by
    by_cases hx : x ∈ L
    · exact blend_smooth hq hb (hlc hx).1
    have ho : IsOpen ((Prod.fst : A × B → A) ⁻¹' Lᶜ) := hl.isClosed.isOpen_compl.preimage
      continuous_fst
    filter_upwards [ho.mem_nhds (show (x,(0 : B)) ∈ Prod.fst ⁻¹' Lᶜ from hx)] with z hz
    have hh : ContDiffAt ℝ ∞ (fun v : A × B => v.1 + q v.1 v.2) z :=
      contDiffAt_fst.add ((hq.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd)
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hz] with v hv
    simp [blend,h0 v.1 hv]
  have hn (x : A) (hx : x ∈ K) : b x = 0 ∨ x ∈ P.prescribed C := by
    by_cases h : x ∈ L
    · exact Or.inr (hlc h)
    exact Or.inl (h0 x h)
  refine ⟨⟨blend C q b,blend_center _ _ _,hd,
    fun x hx => P.blend_vertical (hs hx) (hq' x hx) (hn x hx)⟩,?_⟩
  intro x hx
  have ht : Tendsto (Prod.fst : A × B → A) (𝓝 (x,(0 : B))) (𝓝 x) :=
    continuous_fst.continuousAt
  have he : ∀ᶠ y in 𝓝 x, b y = 1 := mem_interior_iff_mem_nhds.mp (h1 hx)
  filter_upwards [ht.eventually he,ht.eventually (hc hx).2.2] with z hz hc'
  intro hs'
  unfold blend
  rw [hz,hc' hs',one_smul]
  abel

end TwoLink.External.RegularLevel
