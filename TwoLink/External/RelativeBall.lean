module

public import TwoLink.External.RelativeRegular

/-!
# Relative transversality on a closed unit ball

The input map is defined in one target chart, so its open domain
need not contain the whole ball. Compactness is required only for
the inverse image of a smaller closed target ball. The change is
supported in the chosen inner ball in the source and it leaves the
collar untouched.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RelativeSmooth

open scoped ContDiff Topology
open Function Set Filter Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    {U K : Set E} {a b r ε : ℝ}

def band (U : Set E) (f : E → F) (r : ℝ) : Set E :=
  {x ∈ U | ‖x‖ ≤ 1 ∧ ‖f x‖ ≤ r}

def collar (U : Set E) (f : E → F) (a r : ℝ) : Set E :=
  {x ∈ U | a < ‖x‖ ∧ ‖f x‖ < r}

def patch (U : Set E) (f : E → F) (b r : ℝ) : Set E :=
  {x ∈ U | ‖x‖ < b ∧ ‖f x‖ < r}

def level (U : Set E) (f : E → F) : Set E :=
  {x ∈ U | ‖x‖ ≤ 1 ∧ f x = 0}

structure BallRegular (U : Set E) (f g : E → F) (b r ε : ℝ) : Prop where
  change : Refinement U (patch U f b r) (band U g (r/3)) f g ε
  radius : 0 < r
  inner : b < 1
  bounded : ∀ x ∈ patch U f b r, ‖g x‖ < r
  compact : IsCompact (band U g (r/3))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma band_compact (hk : IsCompact K) (hs : K ⊆ {x ∈ U | ‖x‖ ≤ 1})
    (hf : ContinuousOn f U) (h : band U f r ⊆ K) : IsCompact (band U f r) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hc : Continuous (fun x : K => ‖f x.val‖) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (hf.mono (fun _ hx => (hs hx).1))).norm
  have hi : IsCompact {x : K | ‖f x.val‖ ≤ r} := (isClosed_le hc continuous_const).isCompact
  convert hi.image continuous_subtypeVal using 1
  ext x
  refine ⟨fun hx => ⟨⟨x,h hx⟩,hx.2.2,rfl⟩,?_⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨(hs x.property).1,(hs x.property).2,hx⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma patch_open (hu : IsOpen U) (hf : ContinuousOn f U) : IsOpen (patch U f b r) := by
  have hc := (continuousOn_id.norm.prodMk hf.norm)
  exact hc.isOpen_inter_preimage hu (isOpen_Iio.prod isOpen_Iio)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma collar_open (hu : IsOpen U) (hf : ContinuousOn f U) : IsOpen (collar U f a r) := by
  have hc := (continuousOn_id.norm.prodMk hf.norm)
  exact hc.isOpen_inter_preimage hu (isOpen_Ioi.prod isOpen_Iio)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem regularize_ball (hu : IsOpen U) (hf : ContinuousOn f U)
    (ha : a < b) (hb : b < 1) (hr : 0 < r) (hk : IsCompact (band U f r))
    (hs : ContDiffOn ℝ ∞ f (collar U f a r)) (ht : Sard.Regular f (collar U f a r) 0)
    (hε : 0 < ε) : ∃ g : E → F, BallRegular U f g b r ε := by
  have hc : IsCompact (band U f (2*r/3)) :=
    band_compact hk (fun x hx => ⟨hx.1,hx.2.1⟩) hf
      (fun x hx => ⟨hx.1,hx.2.1,hx.2.2.trans (by linarith)⟩)
  have h : band U f (2*r/3) ⊆ patch U f b (5*r/6) ∪ collar U f a r := by
    intro x hx
    have hx' : ‖f x‖ < r := hx.2.2.trans_lt (by linarith)
    rcases lt_or_ge ‖x‖ b with h | h
    · exact Or.inl ⟨hx.1,h,hx.2.2.trans_lt (by linarith)⟩
    exact Or.inr ⟨hx.1,ha.trans_le h,hx'⟩
  obtain ⟨g,hg⟩ := refine_map hu hf (patch_open hu hf) (fun _ hx => hx.1)
    (collar_open hu hf) (fun _ hx => hx.1) hs ht hc h (lt_min hε (show 0 < r/6 by positivity))
  have hsub : band U g (r/3) ⊆ band U f (2*r/3) := by
    intro x hx
    refine ⟨hx.1,hx.2.1,(norm_le_norm_sub_add _ (g x)).trans ?_⟩
    rw [norm_sub_rev]
    linarith [hx.2.2,(hg.close x).trans_le (min_le_right _ _)]
  obtain ⟨D,hd,hp,he⟩ := hg.localized
  have hp' : D ⊆ patch U f b r := by
    intro x hx
    exact ⟨(hp hx).1,(hp hx).2.1,(hp hx).2.2.trans (by linarith)⟩
  refine ⟨g,⟨hg.continuous,fun x => (hg.close x).trans_le (min_le_left _ _),
    ⟨D,hd,hp',he⟩,?_⟩,hr,hb,?_,band_compact hc (fun x hx => ⟨hx.1,hx.2.1⟩) hg.continuous hsub⟩
  · obtain ⟨O,ho,hk,hu,hs,hr⟩ := hg.regular
    exact ⟨O,ho,hsub.trans hk,hu,hs,hr⟩
  · intro x hx
    by_cases hD : x ∈ D
    · refine (norm_le_norm_sub_add _ (f x)).trans_lt ?_
      linarith [(hg.close x).trans_le (min_le_right _ _),(hp hD).2.2]
    rw [he hD]
    exact hx.2.2

namespace BallRegular

variable (h : BallRegular U f g b r ε)

include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem fixed (x : E) (hx : x ∉ patch U f b r) : g x = f x := by
  obtain ⟨_,_,hs,he⟩ := h.change.localized
  exact he (fun hc => hx (hs hc))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem unchanged (x : E) (hx : b ≤ ‖x‖ ∨ r ≤ ‖f x‖) : g x = f x :=
  h.fixed x (fun h' => hx.elim (not_le.mpr h'.2.1) (not_le.mpr h'.2.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem level_band : level U g ⊆ band U g (r/3) := by
  intro x hx
  exact ⟨hx.1,hx.2.1,by rw [hx.2.2,norm_zero]; exact div_nonneg h.radius.le (by norm_num)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem compact_level : IsCompact (level U g) := by
  have hc := Sard.compact_level h.compact
    (h.change.continuous.mono (fun _ hx => hx.1)) 0
  convert hc using 1
  ext x
  exact ⟨fun hx => ⟨h.level_band hx,hx.2.2⟩,fun hx => ⟨hx.1.1,hx.1.2.1,hx.2⟩⟩

omit [FiniteDimensional ℝ E] in
theorem submersion : ∃ O, IsOpen O ∧ level U g ⊆ O ∧ O ⊆ U ∧
    ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, Surjective (fderiv ℝ g x) := by
  obtain ⟨O,ho,hs,hu,hg,hr⟩ := h.change.regular
  exact ⟨_,Sard.regular_open ho hg,fun x hx =>
    ⟨hs (h.level_band hx),hr _ (hs (h.level_band hx)) hx.2.2⟩,
    fun _ hx => hu hx.1,hg.mono (fun _ hx => hx.1),fun _ hx => hx.2⟩

end BallRegular

end TwoLink.External.RelativeSmooth
