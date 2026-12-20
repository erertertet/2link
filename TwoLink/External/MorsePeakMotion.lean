module

public import TwoLink.External.MorsePeakSlide
public import TwoLink.External.MorsePassageTwist

/-!
# A smooth isotopy translating a two-sided circle

Use the one-dimensional slide in the normal coordinate of the tube.
Both the map and its inverse are fixed outside one compact cylinder.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Curve.Tube

open scoped Topology ContDiff Manifold
open Function Filter Set Manifold Morse

variable {X : Type} [TopologicalSpace X] {a : ℝ} {T : Tube X}

open Classical in
def shift (T : Tube X) (f : ℝ × ℝ → ℝ) (t : ℝ) (x : X) :=
  if x ∈ range T.map then T.map (T.base x,f (t,T.scalar x)) else x

lemma shift_map (T : Tube X) (f : ℝ × ℝ → ℝ) (t : ℝ) (x : Sphere 1) (u : ℝ) :
    T.shift f t (T.map (x,u)) = T.map (x,f (t,u)) := by
  rw [shift,ite_eq_left (mem_range_self _),base_map,scalar_map]

lemma shift_inverse (T : Tube X) (f g : ℝ × ℝ → ℝ)
    (h : ∀ t u, g (t,f (t,u)) = u) (t : ℝ) :
    LeftInverse (T.shift g t) (T.shift f t) := by
  intro x
  by_cases hx : x ∈ range T.map
  · obtain ⟨⟨p,u⟩,rfl⟩ := hx
    rw [shift_map,shift_map,h]
  rw [show T.shift f t x = x from ite_eq_right hx]
  exact ite_eq_right hx

variable [ChartedSpace (E 2) X] [T2Space X]

lemma shift_smooth (hT : T.Smooth) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t u, u ∉ Icc (-2) 2 → f (t,u) = u) :
    ContMDiff (timeModel 2) (𝓡 2) ∞ (fun z : X × ℝ => T.shift f z.2 z.1) := by
  intro z
  by_cases hx : z.1 ∈ range T.map
  · have h₁ : ContMDiffAt (timeModel 2) (𝓡 1) ∞ (fun q : X × ℝ => T.base q.1) z :=
      (hT.base hx).comp z contMDiffAt_fst
    have h₂ : ContMDiffAt (timeModel 2) 𝓘(ℝ,ℝ) ∞ (fun q : X × ℝ => T.scalar q.1) z :=
      (hT.scalar hx).comp z contMDiffAt_fst
    have h₃ := (hf.contMDiff _).comp z (contMDiffAt_snd.prodMk_space h₂)
    apply ((hT _).contMDiffAt.comp z (h₁.prodMk h₃)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (T.emb.isOpen_range.mem_nhds hx)] with q hq
    exact ite_eq_left hq
  let K := T.map '' (univ ×ˢ Icc (-2) 2)
  have hk : IsCompact K := (isCompact_univ.prod isCompact_Icc).image T.emb.continuous
  have hz : z.1 ∉ K := fun h' => hx (image_subset_range _ _ h')
  apply contMDiffAt_fst.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (hk.isClosed.isOpen_compl.mem_nhds hz)] with q hq
  by_cases hy : q.1 ∈ range T.map
  · obtain ⟨⟨x,u⟩,he⟩ := hy
    rw [← he,shift_map,h _ _ (fun hu => hq ⟨_,⟨mem_univ _,hu⟩,he⟩)]
  exact ite_eq_right hy

def slide (hT : T.Smooth) (D : Slide a) (t : ℝ) : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X where
  toFun := T.shift D.go t
  invFun := T.shift D.back t
  left_inv := T.shift_inverse _ _ D.left t
  right_inv := T.shift_inverse _ _ D.right t
  contMDiff_toFun := (shift_smooth hT D.smooth D.fixed).comp (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := (shift_smooth hT D.reverse D.back_fixed).comp
    (contMDiff_id.prodMk contMDiff_const)

lemma slide_zero (hT : T.Smooth) (D : Slide a) (x : X) : slide hT D 0 x = x := by
  change T.shift D.go 0 x = x
  by_cases hx : x ∈ range T.map
  · obtain ⟨⟨p,u⟩,rfl⟩ := hx
    rw [shift_map,D.start]
  exact ite_eq_right hx

lemma slide_core (hT : T.Smooth) (D : Slide a) (z : Sphere 1) :
    (T.push (slide hT D 1)).core z = T.map (z,a) := by
  change T.shift D.go 1 (T.map (z,0)) = _
  rw [shift_map,D.finish _ (by simp),zero_add]

lemma slide_scalar (hT : T.Smooth) (D : Slide a) (z : Sphere 1) :
    ∀ᶠ w in 𝓝 (T.map (z,a)), (T.push (slide hT D 1)).scalar w = T.scalar w-a := by
  have hx : ContinuousAt T.scalar (T.map (z,a)) := T.scalar_continuous (mem_range_self _)
  have ht : ∀ᶠ w in 𝓝 (T.map (z,a)), |T.scalar w-a| < 1 :=
    (hx.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simp [scalar_map]))
  filter_upwards [T.emb.isOpen_range.mem_nhds (mem_range_self _),ht] with w hw hu
  obtain ⟨⟨p,t⟩,rfl⟩ := hw
  rw [scalar_map] at hu ⊢
  have he : (T.push (slide hT D 1)).map (p,t-a) = T.map (p,t) := by
    change T.shift D.go 1 (T.map (p,t-a)) = _
    rw [shift_map,D.finish _ hu.le,sub_add_cancel]
  rw [← he,scalar_map]

end TwoLink.External.Curve.Tube
