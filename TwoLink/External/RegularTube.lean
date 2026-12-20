module

public import TwoLink.External.RegularLocalTube

/-!
# Uniform product neighborhoods of compact regular levels

The tube is defined over an open neighborhood of the chosen compact
set in the zero level. It is a diffeomorphism onto an open set,
has the defining function as second coordinate, and can be required
to match given formulas on a closed part of the base.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.RegularLevel

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Topology Manifold

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]
    {P : RegularLevel A B D} {K : Set A}

structure Tube (P : RegularLevel A B D) (K : Set A) where
  map : P.Space × B → A
  base : Set P.Space
  radius : ℝ
  pos : 0 < radius
  opened : IsOpen base
  covers : ∀ x : P.Space, x.val ∈ K → x ∈ base
  center : ∀ x ∈ base, map (x,0) = x.val
  inside : ∀ q ∈ base ×ˢ ball 0 radius, map q ∈ P.U
  proj : ∀ q ∈ base ×ˢ ball 0 radius, P.g (map q) = q.2
  inj : InjOn map (base ×ˢ ball 0 radius)
  regular : ∀ q ∈ base ×ˢ ball 0 radius,
    IsLocalDiffeomorphAt (prodModel D B) 𝓘(ℝ,A) ∞ map q

namespace Tube

variable (T : P.Tube K)

abbrev source := T.base ×ˢ ball (0 : B) T.radius

lemma open_source : IsOpen T.source := T.opened.prod isOpen_ball

lemma local_diffeo : IsLocalDiffeomorphOn (prodModel D B) 𝓘(ℝ,A) ∞ T.map T.source :=
  fun q => T.regular _ q.property

lemma smooth : ContMDiffOn (prodModel D B) 𝓘(ℝ,A) ∞ T.map T.source :=
  T.local_diffeo.contMDiffOn

lemma image_open {S : Set (P.Space × B)} (ho : IsOpen S) (hs : S ⊆ T.source) :
    IsOpen (T.map '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨e,he,h⟩ := T.local_diffeo.isLocalHomeomorphOn x (hs hx)
  rw [h]
  exact mem_of_superset ((e.isOpen_image_of_subset_source (ho.inter e.open_source)
    inter_subset_right).mem_nhds ⟨x,⟨hx,he⟩,rfl⟩) (image_mono inter_subset_left)

lemma open_image : IsOpen (T.map '' T.source) := T.image_open T.open_source Subset.rfl

end Tube

variable [FiniteDimensional ℝ B]

theorem Lift.uniform (F : P.Lift K) (hk : IsCompact K) (hsK : K ⊆ P.locus)
    {Q : P.Space × B → Prop} (hq : ∀ x : P.Space, x.val ∈ K → ∀ᶠ z in 𝓝 (x,(0 : B)), Q z) :
    ∃ T : P.Tube K, T.map = F.tube ∧ ∀ z ∈ T.source, Q z := by
  let L := P.incl ⁻¹' K
  have hl : IsCompact L := P.incl_embedding.isCompact_iff.mpr (by
    rw [Set.image_preimage_eq_of_subset (hsK.trans P.range_incl.ge)]
    exact hk)
  let S := L ×ˢ ({0} : Set B)
  have hs : IsCompact S := hl.prod isCompact_singleton
  have hi : InjOn F.tube S := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨hy,hv⟩ h
    change u = 0 at hu
    change v = 0 at hv
    subst u v
    rw [F.center_tube hx,F.center_tube hy] at h
    exact Prod.ext (Subtype.ext h) rfl
  have hc (q : P.Space × B) (h : q ∈ S) : ContinuousAt F.tube q := by
    obtain ⟨x,z⟩ := q
    obtain rfl : z = 0 := h.2
    exact (F.local_tube h.1).contMDiffAt.continuousAt
  obtain ⟨V,hsv,hv,hj⟩ := uniform_inj hs hi hc (by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    obtain rfl : u = 0 := hu
    exact F.locally_injective hx)
  let W := {q : P.Space × B | F.tube (q.1,0) = q.1.val ∧ F.tube q ∈ P.U ∧
    P.g (F.tube q) = q.2 ∧ IsLocalDiffeomorphAt (prodModel D B) 𝓘(ℝ,A) ∞ F.tube q ∧ Q q}
  have hw : S ⊆ interior W := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    obtain rfl : u = 0 := hu
    have hm : Tendsto (fun z : P.Space × B => z.1.val) (𝓝 (x,0)) (𝓝 x.val) :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt
    have ht : F.tube (x,0) ∈ P.U := (F.center_tube hx).symm ▸ x.property.1
    have ht' := ((F.local_tube hx).contMDiffAt.continuousAt).preimage_mem_nhds
      (P.opened.mem_nhds ht)
    exact mem_interior_iff_mem_nhds.mpr <| (hm.eventually (F.center x.val hx)).and
      ((show ∀ᶠ z in 𝓝 (x,(0 : B)), F.tube z ∈ P.U from ht').and
        ((F.proj_tube hx).and ((F.eventually_local hx).and (hq _ hx))))
  obtain ⟨U,R,ho,hr,hu,hR,hsub⟩ := generalized_tube_lemma hl isCompact_singleton
    (hv.inter isOpen_interior) (subset_inter hsv hw)
  obtain ⟨r,hp,hb⟩ := Metric.mem_nhds_iff.mp (hr.mem_nhds (hR (mem_singleton _)))
  have hh : U ×ˢ ball (0 : B) r ⊆ V ∩ W := fun z hz =>
    ⟨(hsub ⟨hz.1,hb hz.2⟩).1,interior_subset (hsub ⟨hz.1,hb hz.2⟩).2⟩
  refine ⟨⟨F.tube,U,r,hp,ho,fun _ h => hu h,
    fun x hx => (hh (show (x,0) ∈ U ×ˢ ball (0 : B) r from ⟨hx,mem_ball_self hp⟩)).2.1,
    fun _ h => (hh h).2.2.1,fun _ h => (hh h).2.2.2.1,hj.mono (hh.trans inter_subset_left),
    fun _ h => (hh h).2.2.2.2.1⟩,rfl,fun _ h => (hh h).2.2.2.2.2⟩

theorem relative_tube (P : RegularLevel A B D) (hk : IsCompact K) (hs : K ⊆ P.locus)
    {J : Set A} (hj : IsClosed J) {C : A × B → A} (hc : K ∩ J ⊆ P.prescribed C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : P.Tube K, ∀ q ∈ T.source, ‖T.map q - q.1.val‖ < ε ∧
      (q.1.val ∈ J → T.map q = C (q.1.val,q.2)) := by
  obtain ⟨F,hf⟩ := P.exact_lift hk hs (hk.inter_right hj) inter_subset_left hc
  let Q (q : P.Space × B) := ‖F.tube q - q.1.val‖ < ε ∧
    (q.1.val ∈ J → F.tube q = C (q.1.val,q.2))
  have hq (x : P.Space) (hx : x.val ∈ K) : ∀ᶠ q in 𝓝 (x,(0 : B)), Q q := by
    have hm : ContinuousAt (fun q : P.Space × B => q.1.val) (x,0) :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt
    have he : ‖F.tube (x,0) - x.val‖ < ε := by simpa [F.center_tube hx] using hε
    have hn := ((F.local_tube hx).contMDiffAt.continuousAt.sub hm).norm.eventually
      (gt_mem_nhds he)
    apply hn.and
    by_cases hy : x.val ∈ J
    · have ha : Tendsto (fun q : P.Space × B => (q.1.val,q.2)) (𝓝 (x,0)) (𝓝 (x.val,0)) :=
        hm.prodMk_nhds continuousAt_snd
      filter_upwards [ha.eventually (hf x.val ⟨hx,hy⟩)] with p hp
      exact fun _ => hp p.1.property
    filter_upwards [hm.preimage_mem_nhds (hj.isOpen_compl.mem_nhds hy)] with p hp
    exact fun h => (hp h).elim
  obtain ⟨T,he,ht⟩ := F.uniform hk hs hq
  exact ⟨T,fun q h => by rw [he]; exact ht q h⟩

end TwoLink.External.RegularLevel
