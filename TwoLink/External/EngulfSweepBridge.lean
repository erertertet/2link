module

public import TwoLink.External.EngulfSweepGeneral

/-!
# Transferring engulfability through a local perturbation

Join two nearby parametrizations by going from each to a common
intermediate surface. Both legs have an affine parameter and the same
height function. The intermediate direction and a perturbation of the
target can be selected independently by general position.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Filter Topology Function MeasureTheory
open scoped ContDiff

variable {p : ℕ} {B : Set (E p)} {u q : E p → E 5} {H : Height p} {y : E 5}

def offset (H : Height p) (u q : E p → E 5) (x : E p) :=
  u x + H.h x • q x

def Bridge (B : Set (E p)) (H : Height p) (u q : E p → E 5) (y : E 5) : Prop :=
  Regular (affine u (fun _ => y)) (wide B) ∧
    Regular (affine (offset H u q) (fun x => y - q x)) (wide B)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {U Q : T → E p → E 5} {Y : T → E 5} {t : T}

theorem affine_stable (hb : IsCompact B)
    (hr : Regular (affine (U t) (Q t)) (wide B))
    (hu : ∀ x ∈ B, ∀ᶠ z in 𝓝 (t,x), ContDiffAt ℝ ∞ (uncurry U) z)
    (hq : ∀ x ∈ B, ∀ᶠ z in 𝓝 (t,x), ContDiffAt ℝ ∞ (uncurry Q) z) :
    ∀ᶠ s in 𝓝 t, Regular (affine (U s) (Q s)) (wide B) := by
  let F := fun z : T × E p × ℝ => affine (U z.1) (Q z.1) z.2
  apply Regular.stable (f := F) hr (hb.prod isCompact_Icc)
  intro a ha
  let P := fun z : T × E p × ℝ => (z.1,z.2.1)
  have hp : ContDiff ℝ ∞ P := contDiff_fst.prodMk contDiff_snd.fst
  have ht : Tendsto P (𝓝 (t,a)) (𝓝 (t,a.1)) := hp.continuous.continuousAt
  filter_upwards [ht.eventually (hu _ ha.1),ht.eventually (hq _ ha.1)] with z h₁ h₂
  exact (h₁.comp z hp.contDiffAt).add (contDiffAt_snd.snd.smul (h₂.comp z hp.contDiffAt))

theorem Bridge.stable (hb : IsCompact B)
    (hr : Bridge B H (U t) (Q t) (Y t))
    (hu : ∀ x ∈ B, ∀ᶠ z in 𝓝 (t,x), ContDiffAt ℝ ∞ (uncurry U) z)
    (hq : ∀ x ∈ B, ∀ᶠ z in 𝓝 (t,x), ContDiffAt ℝ ∞ (uncurry Q) z)
    (hy : ContDiff ℝ ∞ Y) :
    ∀ᶠ s in 𝓝 t, Bridge B H (U s) (Q s) (Y s) := by
  have h₁ := affine_stable hb (U := U) (Q := fun s _ => Y s) hr.1 hu
    (fun _ _ => Eventually.of_forall fun _ => (hy.comp contDiff_fst).contDiffAt)
  have h₂ := affine_stable hb (U := fun s => offset H (U s) (Q s))
    (Q := fun s x => Y s - Q s x) hr.2
    (fun x hx => ((hu x hx).and (hq x hx)).mono fun z h =>
      h.1.add ((H.smooth.comp contDiff_snd).contDiffAt.smul h.2))
    (fun x hx => (hq x hx).mono fun z h => (hy.comp contDiff_fst).contDiffAt.sub h)
  exact h₁.and h₂

theorem Bridge.perturb (hr : Bridge B H u q y) (hb : IsCompact B)
    (hu : ∀ x ∈ B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hq : ∀ x ∈ B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z) :
    ∀ᶠ d in 𝓝 (0 : E 5), ∀ᶠ v in 𝓝 y, Bridge B H u (fun x => q x + d) v := by
  have hs : ∀ᶠ z : E 5 × E 5 in 𝓝 (0,y), Bridge B H u (fun x => q x + z.1) z.2 := by
    apply Bridge.stable (U := fun _ => u) (Q := fun z x => q x + z.1) (Y := Prod.snd)
      hb _ _ _ contDiff_snd
    · simpa using hr
    · exact fun x hx => (continuousAt_snd.eventually (hu x hx)).mono
        fun z h => h.comp z contDiffAt_snd
    · exact fun x hx => (continuousAt_snd.eventually (hq x hx)).mono
        fun z h => (h.comp z contDiffAt_snd).add contDiffAt_fst.fst
  exact hs.curry_nhds

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X] [T2Space X] {K : Set X}

def Covered (e : Cell X) (K : Set X) (B : Set (E p)) (u : E p → E 5) :=
  ∃ A : Cell X, K ⊆ range A.map ∧ ∀ x ∈ B, e.map (u x) ∈ range A.map

local instance : MeasurableSpace (E 5) := borel _
local instance : BorelSpace (E 5) := ⟨rfl⟩

theorem Bridge.transfer (e : Cell X) (h₀ : AddPoint X) (h₁ : p = 2 → AddPlate 1 X)
    (hp : p = 1 ∨ p = 2) (hk : Thin K) (hb : IsCompact B)
    (hu : ∀ x ∈ B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ u z)
    (hq : ∀ x ∈ B, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z)
    (hm : ∀ x ∈ B, x ∈ tsupport H.h → e.map (u x) ∉ K)
    (hr : Bridge B H u q y) :
    ∃ᶠ d in 𝓝 (0 : E 5),
      let v := offset H u (fun x => q x + d)
      InjOn v B ∧ (∀ x ∈ B, x ∈ tsupport H.h → e.map (v x) ∉ K) ∧
      (Covered e K B v → Covered e K B u) := by
  have hs (x) (hx : x ∈ B) : ContDiffAt ℝ ∞ (offset H u q) x :=
    (hu x hx).self_of_nhds.add (H.smooth.contDiffAt.smul (hq x hx).self_of_nhds)
  have ha := ae_miss e H hp hb hs hk (fun x hx h he => by
    simpa only [offset,he,zero_smul,add_zero] using hm x hx h)
  refine ((often_of_ae ha 0).and_eventually (hr.perturb hb hu hq)).mono ?_
  rintro d ⟨hd,hd'⟩
  let w := fun x => q x + d
  let v := offset H u w
  have hv (x) (hx : x ∈ B) : ContDiffAt ℝ ∞ v x :=
    (hu x hx).self_of_nhds.add
      (H.smooth.contDiffAt.smul ((hq x hx).self_of_nhds.add contDiffAt_const))
  have hv' (x) (hx : x ∈ B) (h : x ∈ tsupport H.h) : e.map (v x) ∉ K := by
    simpa only [v,offset,w,smul_add,add_assoc] using hd x hx h
  have h₂ := ae_few e H hp hb (fun x hx => (hu x hx).self_of_nhds)
    (q := fun _ => 0) (fun _ _ => contDiffAt_const) hk hm
  have h₃ := ae_few e H hp hb hv
    (q := w) (fun x hx => (hq x hx).self_of_nhds.add contDiffAt_const) hk hv'
  obtain ⟨b,⟨hb₁,hb₂⟩,hbr⟩ := ((often_of_ae (h₂.and h₃) y).and_eventually hd').exists
  have hR : Sheet B u (fun _ => b) := ⟨hb,fun _ _ => Eventually.of_forall
    fun _ => contDiffAt_const,hbr.1⟩
  have hS : Sheet B v (fun x => b - w x) :=
    ⟨hb,fun x hx => (hq x hx).mono fun _ h => contDiffAt_const.sub (h.add contDiffAt_const),
      hbr.2⟩
  refine ⟨?_,hv',fun hc => ?_⟩
  · intro x hx z hz he
    have hx' : (x,0) ∈ wide B := ⟨hx,by constructor <;> norm_num⟩
    have hz' : (z,0) ∈ wide B := ⟨hz,by constructor <;> norm_num⟩
    exact congrArg Prod.fst (hS.regular.1 hx' hz' (by simpa only [affine_zero] using he))
  · simp only [sub_zero] at hb₁
    apply (hR.slide H e h₀ h₁ hp hk hb₁).mpr
    obtain ⟨A,hA,hB⟩ := (hS.slide H e h₀ h₁ hp hk hb₂).mp hc
    refine ⟨A,hA,fun x hx => ?_⟩
    simpa only [affine,v,offset,smul_sub,add_assoc,add_sub_cancel] using hB x hx

end TwoLink.External.Engulf.Sweep
