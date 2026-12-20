module

public import TwoLink.External.EngulfSweepInverse

/-!
# Stability of embeddings on compact parameter sets

Apply the local inverse theorem to the joint map which remembers the
parameters. Compactness of the set of pairs controls double points even
when the two arguments approach the diagonal.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Filter Topology Function Set
open scoped ContDiff

theorem tube {A T : Type} [TopologicalSpace A] [TopologicalSpace T]
    {K : Set A} (hk : IsCompact K) {t : T} {P : T → A → Prop}
    (hp : ∀ a ∈ K, ∀ᶠ z : T × A in 𝓝 (t,a), P z.1 z.2) :
    ∀ᶠ s in 𝓝 t, ∀ a ∈ K, P s a := by
  let U := interior {z : T × A | P z.1 z.2}
  have hs : {t} ×ˢ K ⊆ U := by
    rintro ⟨s,a⟩ ⟨hs,ha⟩
    change s = t at hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (hp a ha)
  obtain ⟨V,W,hV,_,ht,hK,h⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  filter_upwards [hV.mem_nhds (ht rfl)] with s hs'
  exact fun a ha => interior_subset (h (a := (s,a)) ⟨hs',hK ha⟩)

variable {A Y T : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {F : A → Y} {x : A} {K : Set A}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y] in
theorem Regular.mono {D : Set A} (h : Regular F K) (hs : D ⊆ K) : Regular F D :=
  ⟨h.1.mono hs,fun _ hx => h.2 _ (hs hx)⟩

theorem Regular.nearby (h : Regular F K) (hk : IsCompact K) :
    ∃ U : Set A, IsOpen U ∧ K ⊆ U ∧ Regular F U := by
  let P := {z : A × A | F z.1 = F z.2 → z.1 = z.2}
  have hp : K ×ˢ K ⊆ interior P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ K at hx
    change y ∈ K at hy
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : F x = F y
    · obtain rfl := h.1 hx hy he
      obtain ⟨L,hl,_⟩ := local_left (h.2 _ hx).1 (h.2 _ hx).2
      exact (hl.prod_nhds hl).mono fun z hz e =>
        hz.1.symm.trans ((congrArg L e).trans hz.2)
    · have hm : ContinuousAt (fun z : A × A => (F z.1,F z.2)) (x,y) :=
        (((h.2 x hx).1.self_of_nhds.continuousAt).comp continuousAt_fst).prodMk_nhds
          (((h.2 y hy).1.self_of_nhds.continuousAt).comp continuousAt_snd)
      exact (hm.eventually (isClosed_diagonal.isOpen_compl.eventually_mem he)).mono
        fun _ hne e => (hne e).elim
  obtain ⟨V,W,hV,hW,hv,hw,hi⟩ := generalized_tube_lemma hk hk isOpen_interior hp
  let S := {x | ContDiffAt ℝ ∞ F x ∧ Injective (fderiv ℝ F x)}
  have hs : K ⊆ interior S := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨L,hl,hd⟩ := local_left (h.2 _ hx).1 (h.2 _ hx).2
    have hf := (h.2 x hx).1
    filter_upwards [hf,eventually_eventually_nhds.mpr hl,
      hf.self_of_nhds.continuousAt.eventually hd] with y hy he hc
    refine ⟨hy,?_⟩
    have heq : L ∘ F =ᶠ[𝓝 y] id := he
    have hder := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y (hc.differentiableAt (by simp)) (hy.differentiableAt (by simp)),
      fderiv_id] at hder
    exact (show LeftInverse (fderiv ℝ L (F y)) (fderiv ℝ F y) from
      fun a => DFunLike.congr_fun hder a).injective
  refine ⟨V ∩ W ∩ interior S,(hV.inter hW).inter isOpen_interior,
    fun x hx => ⟨⟨hv hx,hw hx⟩,hs hx⟩,?_,?_⟩
  · exact fun x hx y hy => interior_subset (hi (a := (x,y)) ⟨hx.1.1,hy.1.2⟩)
  · intro x hx
    exact ⟨(isOpen_interior.eventually_mem hx.2).mono fun _ h => (interior_subset h).1,
      (interior_subset hx.2).2⟩

def remember (f : T × A → Y) (z : T × A) := (z.1,f z)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ T] in
theorem inj_remember {f : T × A → Y} {t : T} (hf : ContDiffAt ℝ ∞ f (t,x)) :
    Injective (fderiv ℝ (remember f) (t,x)) ↔
    Injective (fderiv ℝ (fun a => f (t,a)) x) := by
  let L := fderiv ℝ f (t,x)
  have hd : HasFDerivAt f L (t,x) := (hf.differentiableAt (by simp)).hasFDerivAt
  have hr : HasFDerivAt (remember f) ((ContinuousLinearMap.fst ℝ T A).prod L) (t,x) :=
    hasFDerivAt_fst.prodMk hd
  have hs : HasFDerivAt (fun a => f (t,a)) (L.comp (ContinuousLinearMap.inr ℝ T A)) x :=
    hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [hr.fderiv,hs.fderiv,injective_iff_map_eq_zero,injective_iff_map_eq_zero]
  constructor
  · intro h a ha
    exact congrArg Prod.snd (h (0,a) (Prod.ext rfl ha))
  · rintro h ⟨s,a⟩ he
    have hs' : s = 0 := congrArg Prod.fst he
    subst s
    exact Prod.ext rfl (h a (congrArg Prod.snd he))

theorem Regular.stable {f : T × A → Y} {t : T}
    (h : Regular (fun a => f (t,a)) K) (hk : IsCompact K)
    (hf : ∀ a ∈ K, ∀ᶠ z in 𝓝 (t,a), ContDiffAt ℝ ∞ f z) :
    ∀ᶠ s in 𝓝 t, Regular (fun a => f (s,a)) K := by
  have hr : Regular (remember f) ({t} ×ˢ K) := by
    constructor
    · rintro ⟨u,a⟩ ⟨hu,ha⟩ ⟨v,b⟩ ⟨hv,hb⟩ he
      change u = t at hu
      change v = t at hv
      subst u v
      exact Prod.ext rfl (h.1 ha hb (congrArg Prod.snd he))
    · rintro ⟨s,a⟩ ⟨hs,ha⟩
      change s = t at hs
      subst s
      exact ⟨(hf a ha).mono fun _ h => contDiffAt_fst.prodMk h,
        (inj_remember (hf a ha).self_of_nhds).mpr (h.2 a ha).2⟩
  obtain ⟨U,ho,hs,hu⟩ := hr.nearby (isCompact_singleton.prod hk)
  have hm : ∀ᶠ s in 𝓝 t, ∀ a ∈ K, (s,a) ∈ U :=
    tube hk fun a ha => ho.eventually_mem (hs ⟨rfl,ha⟩)
  have hn : ∀ᶠ s in 𝓝 t, ∀ a ∈ K, ∀ᶠ z in 𝓝 (s,a), ContDiffAt ℝ ∞ f z :=
    tube hk fun a ha => eventually_eventually_nhds.mpr (hf a ha)
  filter_upwards [hm,hn] with s hu' hf'
  constructor
  · intro a ha b hb he
    exact congrArg Prod.snd (hu.1 (hu' _ ha) (hu' _ hb) (Prod.ext rfl he))
  · intro a ha
    refine ⟨?_,(inj_remember (hf' a ha).self_of_nhds).mp (hu.2 _ (hu' _ ha)).2⟩
    have ht : Tendsto (fun u => (s,u)) (𝓝 a) (𝓝 (s,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually (hf' a ha)).mono fun u h =>
      h.comp u (contDiffAt_const.prodMk contDiffAt_id)

end TwoLink.External.Engulf.Sweep
