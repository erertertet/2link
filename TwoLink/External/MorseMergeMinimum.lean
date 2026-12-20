module

public import TwoLink.External.MorseMergeStage

/-!
# Recognizing the sphere of a new minimum

Below its first contact, the side of a minimum contains no older
minimum. At a level in the normal chart, any part of this side
outside the newborn sphere would itself have a minimum. This
characterizes the sphere globally on that level.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Metric Filter Manifold Hyperbola

variable {X : Type} [TopologicalSpace X] {n : ℕ} [ChartedSpace (E n) X]
    {f : X → ℝ} {x y : X} {d : ℝ} {V K : Set X}

private lemma zero_first (N : Normal n f x) (hi : N.index = 0)
    (z : ModelSpace n N.index) : z.1 = 0 := by
  have hh : ∀ u : E N.index, u = 0 := by rw [hi]; exact fun _ => Subsingleton.elim _ _
  exact hh z.1

private lemma zero_height (N : Normal n f x) (hi : N.index = 0)
    (z : ModelSpace n N.index) : height z = ‖z.2‖^2 := by
  rw [height,zero_first N hi]
  simp

private lemma zero_width (N : Normal n f x) (hi : N.index = 0)
    (z : ModelSpace n N.index) : width z = 0 := by
  rw [width,zero_first N hi]
  simp

private lemma in_block (N : Normal n f x) (hi : N.index = 0)
    (hd : N.Fits d) {z : ModelSpace n N.index} (hz : height z ≤ d) :
    z ∈ block N.index (n-N.index) d := by
  refine ⟨?_,(zero_width N hi z).trans_le (sq_nonneg _)⟩
  rw [abs_of_nonneg (show 0 ≤ height z by rw [zero_height N hi]; positivity)]
  linarith [hd.1]

lemma Contact.from_center (C : Contact f K x y V) (N : Normal n f x) (hi : N.index = 0)
    (hd : N.Fits d) (hb : f x + d < f y) {z : X} (hz : f z ≤ f x + d)
    (hs : z ∈ N.e.source) : z ∈ V := by
  let p (t : ℝ) := t • N.e z
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : height (p t) ≤ d := by
    have h : height (N.e z) ≤ d := (N.chart_height hs).trans_le (by linarith)
    rw [zero_height N hi] at h ⊢
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_) h
    change ‖t • (N.e z).2‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have ht : MapsTo p (Icc 0 1) N.e.target :=
    fun t h => hd.2 (in_block N hi hd (he t h))
  have hc : ContinuousOn (N.e.symm ∘ p) (Icc 0 1) :=
    N.e.symm.contMDiffOn_toFun.continuousOn.comp (by unfold p; fun_prop) ht
  refine C.constant (isPreconnected_Icc.image _ hc) ?_
    ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩ C.mem ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
  · rintro _ ⟨t,ht',rfl⟩
    exact (N.inv_height (ht ht')).trans_lt
      ((add_le_add le_rfl (he t ht')).trans_lt hb)
  · dsimp only [Function.comp_apply,p]
    rw [zero_smul]
    exact (congrArg N.e.symm N.zero.symm).trans (N.e.left_inv N.mem)
  dsimp only [Function.comp_apply,p]
  rw [one_smul]
  exact N.e.left_inv hs

variable [T2Space X]

lemma Contact.to_center (C : Contact f K x y V) (N : Normal n f x) (hi : N.index = 0)
    (hk : IsCompact K) (hf : Continuous f)
    (hd : N.Fits d) (hb : f x + d < f y) {z : X} (hz : f z ≤ f x + d)
    (hv : z ∈ V) : z ∉ N.exterior d := by
  intro he
  let S := closure V ∩ (f ⁻¹' Iic (f x+d)) ∩ N.exterior d
  have hc : IsCompact S := by
    have h : IsCompact (closure V) :=
      (hk.of_isClosed_subset isClosed_closure
        (closure_minimal (C.inside.trans interior_subset) hk.isClosed))
    exact (h.inter_right (isClosed_Iic.preimage hf)).inter_right (N.exterior_closed d)
  obtain ⟨a,ha,hm⟩ := hc.exists_isMinOn ⟨z,⟨subset_closure hv,hz⟩,he⟩ hf.continuousOn
  have h₁ : f a ≤ f x + d := ha.1.2
  have h₂ : a ∈ V := by
    by_contra hn
    exact disjoint_left.mp (disjoint_closure C.right disjoint_sdiff_left)
      ⟨h₁.trans_lt hb,hn⟩ ha.1.1
  let T := N.e.symm '' block N.index (n-N.index) d
  have ht : IsCompact T := (block_compact _ _ hd.1).image_of_continuousOn
    (N.e.symm.contMDiffOn_toFun.continuousOn.mono hd.2)
  have ho : a ∉ T := by
    rintro ⟨b,hb',he'⟩
    have hs : a ∈ N.e.source := he' ▸ N.e.map_target (hd.2 hb')
    exact (sq_pos_of_pos hd.1).not_ge ((ha.2 hs).trans_eq (zero_width N hi _))
  have hl : IsLocalMin f a := by
    filter_upwards [C.left.mem_nhds h₂,ht.isClosed.isOpen_compl.mem_nhds ho] with b hv' hb'
    by_contra! h
    have h₃ := h.le.trans h₁
    apply h.not_ge
    refine hm (show b ∈ S from ⟨⟨subset_closure hv',h₃⟩,?_⟩)
    intro hs
    have hp : height (N.e b) ≤ d := (N.chart_height hs).trans_le (by linarith)
    exact (hb' ⟨N.e b,in_block N hi hd hp,N.e.left_inv hs⟩).elim
  exact N.excludes_center hd.1 (C.unique a h₂ hl ▸ ha.2)

section Three

variable [ChartedSpace (E 3) X] [IsManifold (𝓡 3) ∞ X]

omit [IsManifold (𝓡 3) ∞ X] in
lemma Contact.sphere (A : Stage f 0 3) (C : Contact f K A.x y V)
    (hk : IsCompact K) (hf : Continuous f) (hb : f A.x + A.d < f y) (v : A.B.Space) :
    v ∈ range A.crossing.upper.sphereMap ↔ A.B.incl v ∈ V := by
  constructor
  · rintro ⟨u,rfl⟩
    exact C.from_center A.N A.neg A.prod.fits hb (A.B.height _).le
      (A.N.outside_iff.mp (A.crossing.upper.sphere_not_mem u)).1
  intro hv
  have he := C.to_center A.N A.neg hk hf A.prod.fits hb (A.B.height v).le hv
  exact ⟨_,A.crossing.upper.sphere_right he⟩

lemma Contact.once (A : Stage f 0 3) (D : Stage f 1 2)
    (C : Contact f K A.x D.x V) (hk : IsCompact K) (hf : Continuous f)
    {L : EndShift 3 f (f A.x+A.d)} {R : EndShift 3 f (f D.x-D.d)}
    (P : Passage A.B D.A L R) : A.Once D P := by
  have hb := sub_lt_self (f D.x) D.positive
  unfold Stage.Once
  simp_rw [C.sphere A hk hf (P.ab.trans hb),C.passage P hb]
  exact C.one_center D

end Three

end TwoLink.External.Morse.Merge
