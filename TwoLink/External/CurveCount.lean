module

public import TwoLink.External.CurvePieces

/-!
# Intersection bounds for an annulus and its twist

Each new circle contributes at most the crossings on its original
interval plus the crossings of the auxiliary arc. A crossing of the
auxiliary arc forces a crossing on each new circle.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve.Tube

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {T U Z : Tube X} {b : Sphere 1} {W : Window} {L w e : ℝ}
  {R : ℝ × ℝ → X} {γ : ℝ → X}

lemma TransverseAt.symm {p : X} (h : T.TransverseAt U p)
    (hT : T.Smooth) (hU : U.Smooth) (hp : p ∈ T.trace ∩ U.trace) : U.TransverseAt T p := by
  let F := fun x => (T.scalar x,U.scalar x)
  have hh : IsLocalDiffeomorph plane plane ∞ Prod.swap :=
    plane_local (g := Prod.swap) (contDiff_snd.prodMk contDiff_fst)
      (contDiff_snd.prodMk contDiff_fst) (fun _ => rfl) (fun _ => rfl)
  change Bijective (mfderiv (𝓡 2) plane (Prod.swap ∘ F) p)
  rw [mfderiv_comp p ((hh _).contMDiffAt.mdifferentiableAt (by simp))
    ((pair_smooth hT hU hp).mdifferentiableAt (by simp))]
  exact ((hh _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp h

lemma Transverse.symm (h : T.Transverse U) (hT : T.Smooth) (hU : U.Smooth) :
    U.Transverse T := fun p hp => (h p ⟨hp.2,hp.1⟩).symm hT hU ⟨hp.2,hp.1⟩

structure Estimate (T U : Tube X) (n : ℕ) (k : ℕ) : Prop where
  transverse : T.Transverse U
  finite : (T.trace ∩ U.trace).Finite
  bound : (T.trace ∩ U.trace).ncard ≤ n+k
  occurs : 0 < k → 0 < (T.trace ∩ U.trace).ncard

lemma estimate {n k : ℕ} {f g : ℝ → X} {I J : Set ℝ}
    (ht : T.Transverse U ∧ T.trace ∩ U.trace = f '' I ∪ g '' J)
    (hi : I.Finite) (hj : J.Finite) (hn : I.ncard ≤ n) (hk : J.ncard ≤ k)
    (hp : 0 < k → J.Nonempty) : Estimate T U n k := by
  have hf : (T.trace ∩ U.trace).Finite := ht.2.symm ▸ (hi.image f).union (hj.image g)
  refine ⟨ht.1,hf,?_,?_⟩
  · rw [ht.2]
    exact (ncard_union_le _ _).trans (add_le_add
      ((ncard_image_le hi).trans hn) ((ncard_image_le hj).trans hk))
  · intro h
    rw [ncard_pos hf,ht.2]
    exact ((hp h).image g).mono subset_union_right

namespace Layout

variable (h : Layout T U b W L w R γ)
include h

omit [ChartedSpace (E 2) X] h in
lemma central_bound (hf : (T.hits (Icc 0 W.d) (U.round b)).Finite) :
    (T.hits (Icc (-1) 1) (leaf (U.crossing b W) 0)).Finite ∧
    (T.hits (Icc (-1) 1) (leaf (U.crossing b W) 0)).ncard ≤
      (T.hits (Icc 0 W.d) (U.round b)).ncard := by
  rw [crossing_zero]
  have hm : MapsTo W.center (T.hits (Icc (-1) 1) (U.round b ∘ W.center))
      (T.hits (Icc 0 W.d) (U.round b)) := fun _ ht => ⟨W.center_range ht.1,ht.2⟩
  have hi := W.center_strict.injOn.mono (show T.hits (Icc (-1) 1) (U.round b ∘ W.center)
    ⊆ Icc (-1) 1 from inter_subset_left)
  exact ⟨hf.of_injOn hm hi,ncard_le_ncard_of_injOn _ (fun t ht => hm ht) hi hf⟩

lemma return_bound (hf : (T.hits (Icc 0 L) γ).Finite) :
    (T.hits (Icc 0 W.d) (leaf (returnArc W L R) 0)).Finite ∧
    (T.hits (Icc 0 W.d) (leaf (returnArc W L R) 0)).ncard ≤
      (T.hits (Icc 0 L) γ).ncard := by
  rw [h.return_zero]
  have hm : MapsTo (W.time L) (T.hits (Icc 0 W.d) (γ ∘ W.time L))
      (T.hits (Icc 0 L) γ) := fun t ht => ⟨W.time_range h.bridge.pos t,ht.2⟩
  have hi := (W.time_anti h.bridge.pos).injOn.mono
    (show T.hits (Icc 0 W.d) (γ ∘ W.time L) ⊆ Icc 0 W.d from inter_subset_left)
  exact ⟨hf.of_injOn hm hi,ncard_le_ncard_of_injOn _ (fun t ht => hm ht) hi hf⟩

lemma occurs (hf : (T.hits (Icc 0 L) γ).Finite) (hd : T.Simple (Icc 0 L) γ) :
    ∀ᶠ e in 𝓝 (0:ℝ), 0 < (T.hits (Icc 0 L) γ).ncard →
      (T.hits (Icc 0 W.d) (leaf (returnArc W L R) e)).Nonempty := by
  by_cases hp : 0 < (T.hits (Icc 0 L) γ).ncard
  · obtain ⟨t,ht,hγ⟩ := (ncard_pos hf).mp hp
    obtain ⟨r,hr,he⟩ := W.time_surj L ht
    have hh : γ t ∈ T.trace := hγ
    have hl : 0 < r := hr.1.lt_of_ne (fun he' => h.left (by
      rw [← he,← he',W.time_zero,h.bridge.stop] at hh;simpa [round] using hh))
    have hu : r < W.d := hr.2.lt_of_ne (fun he' => h.right (by
      rw [← he,he',W.time_end,h.bridge.start] at hh;exact hh))
    have hm : leaf (returnArc W L R) 0 r ∈ T.trace := by rw [h.return_zero,comp_apply,he];exact hh
    exact (perturb_hit h.first h.collar.return_smooth hm (h.return_simple hd r ⟨hr,hm⟩)
      (Icc_mem_nhds hl hu)).mono (fun _ h _ => h)
  exact Eventually.of_forall (fun _ he => False.elim (hp he))

theorem realize [T2Space X] (hf : (T.hits (Icc 0 W.d) (U.round b)).Finite)
    (hg : (T.hits (Ioo W.d 1) (U.round b)).Finite)
    (hk : (T.hits (Icc 0 L) γ).Finite) (hd : T.Simple (Icc 0 L) γ) :
    ∃ (Z : Tube X) (D : X ≃ₘ⟮𝓡 2,𝓡 2⟯ X), Z.Smooth ∧
      U.Transverse Z ∧ (U.trace ∩ Z.trace).ncard = 1 ∧ Z.Dehn D (-1) ∧
      Estimate T Z (T.hits (Icc 0 W.d) (U.round b)).ncard (T.hits (Icc 0 L) γ).ncard ∧
      Estimate T (U.push D) (T.hits (Ioo W.d 1) (U.round b)).ncard (T.hits (Icc 0 L) γ).ncard := by
  obtain ⟨hi,hn⟩ := central_bound hf
  obtain ⟨hj,hm⟩ := h.return_bound hk
  have hc := perturb_upper h.first isCompact_Icc
    (fun _ _ => Eventually.of_forall (crossing_smooth h.second b W)) hi h.central_simple
  have hr := perturb_upper h.first isCompact_Icc
    (fun _ _ => h.collar.return_smooth) hj (h.return_simple hd)
  obtain ⟨e,he,hs,⟨hf',hd',hn'⟩,⟨hg',hd'',hm'⟩,hp⟩ :=
    (h.ready_small.and ((h.margin_small.and (hc.and (hr.and (h.occurs hk hd)))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨Z,hZ⟩ := he.wrap h.second
  exact ⟨Z,hZ.turn,hZ.smooth,hZ.transverse h.second,ncard_eq_one.mpr ⟨_,hZ.inter⟩,hZ.dehn,
    estimate (hZ.core_pieces h hs hd' hd) hf' hk (hn'.trans hn) le_rfl (ncard_pos hk).mp,
    estimate (hZ.turn_pieces h hs hd'') hg hg' le_rfl (hm'.trans hm) hp⟩

end Layout
end TwoLink.External.Curve.Tube
