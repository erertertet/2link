module

public import TwoLink.External.MorsePerturb

/-!
# Separation of critical values

Use perturbations which are locally constant near every critical
point. Small parameters preserve the critical locus on the compact
set. Finitely many forbidden values can then be avoided successively.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    [IsManifold (𝓡 n) ∞ X] {U K D : Set X} {a : X} {f b g : X → ℝ}

def shift (hf : Smooth n f) (hb : Smooth n b) : Family n X ℝ where
  map t x := f x + t * b x
  smooth t := hf.add ((show ContDiff ℝ ∞ (fun y : ℝ => t*y) from
    contDiff_const.mul contDiff_id).contMDiff.comp hb)
  joint _ _ hz t := ((local_smooth hf hz).comp (_,t) contDiffAt_fst).add
    (contDiffAt_snd.mul ((local_smooth hb hz).comp _ contDiffAt_fst))

lemma shift_zero (hf : Smooth n f) (hb : Smooth n b) : (shift hf hb).map 0 = f := by
  funext x
  simp [shift]

lemma shift_preserves (hf : Smooth n f) (hb : Smooth n b) (hk : IsCompact K)
    (hm : MorseOn n f K) (h : ∀ x ∈ points n f K, ∃ c, ∀ᶠ y in 𝓝 x, b y = c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), points n ((shift hf hb).map t) K = points n f K ∧
      MorseOn n ((shift hf hb).map t) K := by
  let V := {x | ∃ c, ∀ᶠ y in 𝓝 x, b y = c}
  have ho : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨c,hc⟩
    filter_upwards [hc.eventually_nhds] with y hy
    exact ⟨c,hy⟩
  let F := shift hf hb
  have ha : ∀ x ∈ K ∩ Vᶜ, ¬Critical n (F.map 0) x := by
    rw [show F.map 0 = f from shift_zero hf hb]
    exact fun x hx hc => hx.2 (h x ⟨hx.1,hc⟩)
  filter_upwards [F.avoid (hk.inter_right ho.isClosed_compl) ha] with t ht
  have he (x : X) (hx : x ∈ V) : ∃ c, ∀ᶠ y in 𝓝 x, F.map t y = f y + c := by
    obtain ⟨c,hc⟩ := hx
    exact ⟨t*c,hc.mono fun y hy => by simp only [F,shift,hy]⟩
  have hs : points n (F.map t) K = points n f K := by
    ext x
    change x ∈ K ∧ Critical n (F.map t) x ↔ x ∈ K ∧ Critical n f x
    refine and_congr_right fun hx => ?_
    by_cases hv : x ∈ V
    · obtain ⟨c,hc⟩ := he x hv
      exact critical_congr hf (F.smooth t) hc
    exact iff_of_false (ht x ⟨hx,hv⟩) (fun hc => hv (h x ⟨hx,hc⟩))
  refine ⟨hs,fun x hx => ?_⟩
  have hx' := hs ▸ hx
  obtain ⟨c,hc⟩ := he x (h x hx')
  exact (hm x hx').congr hc

lemma points_subset (hf : Smooth n f) (hg : Smooth n g)
    (hs : points n f K ⊆ U) (he : ∀ x ∉ U, g =ᶠ[𝓝 x] f) : points n g K ⊆ U := by
  rintro x ⟨hx,hc⟩
  by_contra h
  have ha : ∀ᶠ y in 𝓝 x, g y = f y + 0 := by
    filter_upwards [he x h] with y hy
    rw [hy,add_zero]
  exact h (hs ⟨hx,(critical_congr hf hg ha).mp hc⟩)

variable [T2Space X] [SecondCountableTopology X] {ε : ℝ}

lemma shift_step (hf : Smooth n f) (hg : Smooth n g) (hk : IsCompact K) (hu : IsOpen U)
    (hs : points n g K ⊆ U) (hm : MorseOn n g K) (he : ∀ x ∉ U, g =ᶠ[𝓝 x] f)
    (hc : ∀ x ∈ K, |g x - f x| < ε) (ha : a ∈ points n g K) (ha' : a ∉ D)
    (hd : D ⊆ points n g K) (hi : InjOn g D) :
    ∃ q : X → ℝ, Smooth n q ∧ (∀ x ∉ U, q =ᶠ[𝓝 x] f) ∧
      (∀ x ∈ K, |q x - f x| < ε) ∧ MorseOn n q K ∧
      points n q K = points n g K ∧ InjOn q (insert a D) := by
  let S := points n g K
  have hfin := hm.finite hg hk
  let V := U ∩ (S \ {a})ᶜ
  have ho : IsOpen V := hu.inter hfin.sdiff.isClosed.isOpen_compl
  have h₀ : a ∈ V := ⟨hs ha,fun h => h.2 (mem_singleton _)⟩
  obtain ⟨b,hb,h₁,hz⟩ := cutoff n ho h₀
  have hn (x : X) (hx : x ∈ S) (h : x ≠ a) : ∀ᶠ y in 𝓝 x, b y = 0 :=
    hz x (fun hv => hv.2 ⟨hx,h⟩)
  have hl (x : X) (hx : x ∈ S) : ∃ c, ∀ᶠ y in 𝓝 x, b y = c := by
    by_cases hx' : x = a
    · subst x; exact ⟨1,h₁⟩
    exact ⟨0,hn x hx hx'⟩
  let F := shift hg hb
  have hp := shift_preserves hg hb hk hm hl
  have ht := F.close (t := 0) hk hf.continuous (ε := ε) (by
    rw [show F.map 0 = g from shift_zero hg hb]
    exact hc)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hp.and ht)
  obtain ⟨t,ht',hav⟩ := (Ioo_infinite hr).exists_notMem_finite
    ((hfin.subset hd).image (fun x => g x - g a))
  have ht₀ : t ∈ ball (0 : ℝ) r := mem_ball_zero_iff.mpr
    (by rw [Real.norm_of_nonneg ht'.1.le]; exact ht'.2)
  obtain ⟨⟨hS,hM⟩,hC⟩ := hr' ht₀
  have hD (x : X) (hx : x ∈ D) : F.map t x = g x := by
    have hne : x ≠ a := fun h => ha' (h ▸ hx)
    simp [F,shift,(hn x (hd hx) hne).self_of_nhds]
  refine ⟨F.map t,F.smooth t,?_,hC,hM,hS,(injOn_insert ha').mpr ⟨?_,?_⟩⟩
  · intro x hx
    filter_upwards [hz x (fun h => hx h.1),he x hx] with y hy hy'
    simp [F,shift,hy,hy']
  · intro x hx y hy hxy
    exact hi hx hy ((hD x hx).symm.trans (hxy.trans (hD y hy)))
  rintro ⟨x,hx,heq⟩
  rw [hD x hx] at heq
  have hfa : F.map t a = g a + t := by simp [F,shift,h₁.self_of_nhds]
  exact hav ⟨x,hx,by change g x - g a = t; rw [heq,hfa,add_sub_cancel_left]⟩

theorem separate (hf : Smooth n f) (hg : Smooth n g) (hk : IsCompact K) (hu : IsOpen U)
    (hs : points n g K ⊆ U) (hm : MorseOn n g K) (he : ∀ x ∉ U, g =ᶠ[𝓝 x] f)
    (hc : ∀ x ∈ K, |g x - f x| < ε) :
    ∃ q : X → ℝ, Smooth n q ∧ (∀ x ∉ U, q =ᶠ[𝓝 x] f) ∧
      (∀ x ∈ K, |q x - f x| < ε) ∧ MorseOn n q K ∧
      points n q K = points n g K ∧ InjOn q (points n g K) := by
  suffices H : ∀ D : Set X, D.Finite → D ⊆ points n g K →
      ∃ q : X → ℝ, Smooth n q ∧ (∀ x ∉ U, q =ᶠ[𝓝 x] f) ∧
        (∀ x ∈ K, |q x - f x| < ε) ∧ MorseOn n q K ∧
        points n q K = points n g K ∧ InjOn q D from H _ (hm.finite hg hk) Subset.rfl
  intro D hD
  induction D, hD using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨g,hg,he,hc,hm,rfl,injOn_empty _⟩
  | @insert a D ha _ ih =>
    intro h
    obtain ⟨ha',hd⟩ := insert_subset_iff.mp h
    obtain ⟨q,hq,hqf,hqc,hqm,hqe,hqi⟩ := ih hd
    rw [← hqe] at ha' hd hs
    obtain ⟨p,hp,hpf,hpc,hpm,hpe,hpi⟩ :=
      shift_step hf hq hk hu hs hqm hqf hqc ha' ha hd hqi
    exact ⟨p,hp,hpf,hpc,hpm,hpe.trans hqe,hpi⟩

theorem relative (hf : Smooth n f) (hk : IsCompact K) (hu : IsOpen U)
    (hs : points n f K ⊆ U) (hε : 0 < ε) :
    ∃ g : X → ℝ, Smooth n g ∧ (∀ x ∉ U, g =ᶠ[𝓝 x] f) ∧
      (∀ x ∈ K, |g x - f x| < ε) ∧ MorseOn n g K ∧
      (points n g K).Finite ∧ InjOn g (points n g K) := by
  obtain ⟨g,hg,he,hc,hm⟩ := approximate hf hk hu hs hε
  obtain ⟨q,hq,hqf,hqc,hqm,hqe,hqi⟩ :=
    separate hf hg hk hu (points_subset hf hg hs he) hm he hc
  exact ⟨q,hq,hqf,hqc,hqm,hqm.finite hq hk,hqe.symm ▸ hqi⟩

end TwoLink.External.Morse
