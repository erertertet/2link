module

public import TwoLink.External.FrameField

/-!
# Thickening a smooth sphere to first order

Local translations in target charts realize the prescribed transverse
derivative. The zero section stays fixed at each step. The derivative
contributions add, so overlapping patches require no compatibility
away from the zero section.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FrameTube

open scoped Manifold ContDiff Topology
open Function Set Filter Metric Manifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (E 5) Y]

variable {m : ℕ}

abbrev model (m : ℕ := 2) := (𝓡 m).prod (𝓡 (5-m))

def vertical {b : ℕ} (g : E b → Y) (v : E b) : E 5 :=
  tangentSpaceCastModel (𝓡 5) (g 0) (mfderiv (𝓡 b) (𝓡 5) g 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E b)).symm v))

structure Germ {f : Sphere m → Y} (T : Transverse (Y := Y) f) (a : Sphere m → ℝ) where
  map : Sphere m × E (5-m) → Y
  core : ∀ x, map (x,0) = f x
  smooth : ∀ x, ∀ᶠ q in 𝓝 (x,(0 : E (5-m))), ContMDiffAt (model m) (𝓡 5) ∞ map q
  normal : ∀ x v, vertical (fun u => map (x,u)) v =
    tangentSpaceCastModel (𝓡 5) (f x) (a x • T.field x v)

variable [IsManifold (𝓡 5) ∞ Y]

lemma vertical_chart {b : ℕ} {g : E b → Y} {y p : Y} (he : g 0 = y)
    (hs : ContMDiffAt (𝓡 b) (𝓡 5) ∞ g 0) (hy : y ∈ (chart p).source)
    (A : E b →L[ℝ] TangentSpace (𝓡 5) y) :
    (∀ v, vertical g v = tangentSpaceCastModel (𝓡 5) y (A v)) ↔
      fderiv ℝ (chart p ∘ g) 0 = (coord p y).comp A := by
  subst y
  have hc := mdifferentiable_chart (I := 𝓡 5) p
  have hh := mvfderiv_comp 0 (hc.mdifferentiableAt hy) (hs.mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv] at hh
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E b)
  have he' (v) : fderiv ℝ (chart p ∘ g) 0 v =
      coord p (g 0) (mfderiv (𝓡 b) (𝓡 5) g 0 (e.symm v)) := by
    have h := DFunLike.congr_fun hh (e.symm v)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e.apply_symm_apply] at h
    exact h
  constructor
  · intro h
    ext v : 1
    rw [he']
    exact congrArg (coord p _) ((tangentSpaceCastModel (𝓡 5) _).injective (h v))
  · intro h v
    have hv := he' v
    rw [h] at hv
    exact congrArg (tangentSpaceCastModel (𝓡 5) _) ((coord_bijective hy).1 hv.symm)

variable {f : Sphere m → Y} {T : Transverse f} {a : Sphere m → ℝ}

namespace Germ

variable (G : Germ T a)

def initial (T : Transverse f) (hf : GP.Smooth f) : Germ T 0 where
  map z := f z.1
  core _ := rfl
  smooth _ := Eventually.of_forall fun _ => (hf.comp contMDiff_fst) _
  normal x v := by
    dsimp [vertical]
    rw [mfderiv_const]
    simp

omit [IsManifold (𝓡 5) ∞ Y] in
lemma fiber_smooth (x : Sphere m) :
    ContMDiffAt (𝓡 (5-m)) (𝓡 5) ∞ (fun v => G.map (x,v)) 0 :=
  (G.smooth x).self_of_nhds.comp 0 (contMDiffAt_const.prodMk contMDiffAt_id)

lemma chart_eq (x : Sphere m) (p : Y) (hx : f x ∈ (chart p).source) :
    fderiv ℝ (fun v => chart p (G.map (x,v))) 0 =
      (coord p (f x)).comp (a x • T.field x) :=
  (vertical_chart (G.core x) (G.fiber_smooth x) hx _).mp (G.normal x)


variable (A : GP.Patch Y m)

/-- The change to the chart coordinates, linear in the normal parameter. -/
def shift (x : Sphere m) : E (5-m) →L[ℝ] E 5 :=
  (coord A.p (f x)).comp (A.b x • T.field x)

def expr (z : Sphere m × E (5-m)) := chart A.p (G.map z) + shift (T := T) A z.1 z.2

open Classical in
def moved (z : Sphere m × E (5-m)) :=
  if G.map z ∈ (chart A.p).source then (chart A.p).symm (G.expr A z) else G.map z

omit [IsManifold (𝓡 5) ∞ Y] in
lemma moved_fixed (z : Sphere m × E (5-m)) (hz : z.1 ∉ A.K) : G.moved A z = G.map z := by
  by_cases he : G.map z ∈ (chart A.p).source
  · simp [moved,expr,shift,A.zero z.1 hz,he,(chart A.p).left_inv he]
  · exact ite_eq_right he

omit [IsManifold (𝓡 5) ∞ Y] in
lemma moved_core (x : Sphere m) : G.moved A (x,0) = f x := by
  by_cases he : f x ∈ (chart A.p).source
  · simp [moved,expr,G.core,he,(chart A.p).left_inv he]
  · simp [moved,G.core,he]

lemma expr_smooth (x : Sphere m) (hf : GP.Smooth f) (hx : f x ∈ (chart A.p).source) :
    ∀ᶠ z in 𝓝 (x,(0 : E (5-m))), ContMDiffAt (model m) (𝓡 5) ∞ (G.expr A) z := by
  have hh : G.map (x,0) ∈ (chart A.p).source := by rw [G.core]; exact hx
  have ht := (G.smooth x).self_of_nhds.continuousAt
  filter_upwards [G.smooth x,ht.eventually ((chart A.p).open_source.mem_nhds hh),
    (hf.continuous.comp continuous_fst).continuousAt.eventually
      ((chart A.p).open_source.mem_nhds hx)] with z hz hz' hz''
  have h₁ : ContMDiffAt (model m) (𝓡 5) ∞ (chart A.p ∘ G.map) z :=
    (contMDiffOn_chart.contMDiffAt ((chart A.p).open_source.mem_nhds hz')).comp z hz
  have h₂ := (T.smooth A.p z.1 hz'').comp z
    (contMDiffAt_fst (I := 𝓡 m) (J := 𝓡 (5-m)))
  have h₃ := (A.smooth.comp (contMDiff_fst (I := 𝓡 m) (J := 𝓡 (5-m)))) z
  refine h₁.add ?_
  have he : (fun w : Sphere m × E (5-m) => shift (T := T) A w.1 w.2) =
      (fun w : Sphere m × E (5-m) => A.b w.1) • (fun w : Sphere m × E (5-m) => (coord A.p (f w.1)).comp (T.field w.1) w.2) := by
    ext w : 1
    simp [shift]
  rw [he]
  exact h₃.smul (h₂.clm_apply contMDiffAt_snd)

lemma moved_near (x : Sphere m) (hf : GP.Smooth f) (hx : f x ∈ (chart A.p).source) :
    ∀ᶠ z in 𝓝 (x,(0 : E (5-m))), G.map z ∈ (chart A.p).source ∧
      G.expr A z ∈ (chart A.p).target := by
  have hh : G.map (x,0) ∈ (chart A.p).source := by rw [G.core]; exact hx
  have hk : G.expr A (x,0) ∈ (chart A.p).target := by
    simpa [expr] using (chart A.p).map_source hh
  exact ((G.smooth x).self_of_nhds.continuousAt.eventually
    ((chart A.p).open_source.mem_nhds hh)).and
      ((G.expr_smooth A x hf hx).self_of_nhds.continuousAt.eventually
        ((chart A.p).open_target.mem_nhds hk))


lemma moved_smooth (hf : GP.Smooth f) (hA : MapsTo f A.K (chart A.p).source)
    (x : Sphere m) : ∀ᶠ z in 𝓝 (x,(0 : E (5-m))), ContMDiffAt (model m) (𝓡 5) ∞ (G.moved A) z := by
  by_cases hx : f x ∈ (chart A.p).source
  · filter_upwards [G.expr_smooth A x hf hx,(G.moved_near A x hf hx).eventually_nhds]
      with z hz hn
    have he : ContMDiffAt (𝓡 5) (𝓡 5) ∞ (chart A.p).symm (G.expr A z) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chart A.p).open_target.mem_nhds hn.self_of_nhds.2)
    apply (he.comp z hz).congr_of_eventuallyEq
    exact hn.mono fun _ h => ite_eq_left h.1
  · have hn : x ∉ A.K := fun h => hx (hA h)
    have hh : ∀ᶠ z in 𝓝 (x,(0 : E (5-m))), z.1 ∉ A.K :=
      continuous_fst.continuousAt.eventually (A.closed.isOpen_compl.mem_nhds hn)
    filter_upwards [G.smooth x,hh.eventually_nhds] with z hz hn'
    exact hz.congr_of_eventuallyEq (hn'.mono (G.moved_fixed A))

lemma moved_normal (hf : GP.Smooth f) (hA : MapsTo f A.K (chart A.p).source)
    (x : Sphere m) : ∀ v, vertical (fun u => G.moved A (x,u)) v =
      tangentSpaceCastModel (𝓡 5) (f x) ((a + A.b) x • T.field x v) := by
  by_cases hx : f x ∈ (chart A.p).source
  · have hm : ContMDiffAt (𝓡 (5-m)) (𝓡 5) ∞ (fun v => G.moved A (x,v)) 0 :=
      (G.moved_smooth A hf hA x).self_of_nhds.comp 0
        (contMDiffAt_const.prodMk contMDiffAt_id)
    apply (vertical_chart (G.moved_core A x) hm hx ((a + A.b) x • T.field x)).mpr
    have hh : Continuous (fun u : E (5-m) => (x,u)) := continuous_const.prodMk continuous_id
    have he : chart A.p ∘ (fun u => G.moved A (x,u)) =ᶠ[𝓝 (0 : E (5-m))]
        (fun u => chart A.p (G.map (x,u))) + ⇑(shift (T := T) A x) := by
      filter_upwards [hh.continuousAt.eventually (G.moved_near A x hf hx)] with v hv
      rw [comp_apply,moved,ite_eq_left hv.1]
      exact (chart A.p).right_inv hv.2
    have hh' : G.map (x,0) ∈ (chart A.p).source := by rw [G.core]; exact hx
    have hd : DifferentiableAt ℝ (fun u => chart A.p (G.map (x,u))) 0 :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chart A.p).open_source.mem_nhds hh')).comp 0
          (G.fiber_smooth x))).differentiableAt (by simp)
    rw [he.fderiv_eq,fderiv_add hd (shift (T := T) A x).differentiableAt,
      G.chart_eq x A.p hx,(shift (T := T) A x).fderiv]
    ext v : 1
    simp [shift,add_smul]
  · have hn : x ∉ A.K := fun h => hx (hA h)
    have he : (fun u => G.moved A (x,u)) = (fun u => G.map (x,u)) :=
      funext fun _ => G.moved_fixed A _ hn
    rw [he]
    simpa [A.zero x hn] using G.normal x

def addPatch (hf : GP.Smooth f) (hA : MapsTo f A.K (chart A.p).source) :
    Germ T (a + A.b) where
  map := G.moved A
  core := G.moved_core A
  smooth := G.moved_smooth A hf hA
  normal := G.moved_normal A hf hA


theorem finite {ι : Type} (T : Transverse f) (hf : GP.Smooth f) (B : ι → GP.Patch Y m)
    (hB : ∀ i, MapsTo f (B i).K (chart (B i).p).source) (J : Finset ι) :
    Nonempty (Germ T (∑ i ∈ J, (B i).b)) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨initial T hf⟩
  | @insert i J hi ih =>
    obtain ⟨F⟩ := ih
    rw [Finset.sum_insert hi,add_comm]
    exact ⟨F.addPatch (B i) hf (hB i)⟩

theorem exists_positive (T : Transverse f) (hf : GP.Smooth f) :
    ∃ (a : Sphere m → ℝ), (∀ x, 0 < a x) ∧ Nonempty (Germ T a) := by
  let g : C(Sphere m,Y) := ⟨f,hf.continuous⟩
  obtain ⟨J,B,hc,hB⟩ := GP.finite_cover g
  refine ⟨_,?_,finite T hf B (fun i x hx => hB i x hx) .univ⟩
  intro x
  obtain ⟨i,hi⟩ := hc x
  rw [Finset.sum_apply]
  exact Finset.sum_pos' (fun j _ => ((B j).bound x).1)
    ⟨i,Finset.mem_univ _,by rw [(B i).in_core hi]; exact zero_lt_one⟩

omit [IsManifold (𝓡 5) ∞ Y] in
lemma derivative (x : Sphere m) (ha : 0 < a x) :
    Injective (mfderiv (model m) (𝓡 5) G.map (x,0)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [mfderiv_prod_eq_add_apply ((G.smooth x).self_of_nhds.mdifferentiableAt (by simp))] at hv
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E (5-m))) v.2
  have hn : vertical (fun u => G.map (x,u)) w =
      tangentSpaceCastModel (𝓡 5) (f x) (T.field x (a x • w)) := by
    rw [map_smul]
    exact G.normal x w
  have ht : mfderiv (𝓡 m) (𝓡 5) f x v.1 + T.field x (a x • w) = 0 := by
    apply (tangentSpaceCastModel (𝓡 5) (f x)).injective
    rw [map_add,map_zero,← hn]
    have he : (fun z => G.map (z,(0:E (5-m)))) = f := funext G.core
    have hh := congrArg (tangentSpaceCastModel (𝓡 5) (G.map (x,0))) hv
    rw [map_add,map_zero] at hh
    have hg : (fun z => G.map (z,(0:E (5-m)))) =ᶠ[𝓝 x] f := eventuallyEq_of_mem univ_mem (fun _ _ => congrFun he _)
    change tangentSpaceCastModel (𝓡 5) (G.map (x,0))
      (mfderiv (𝓡 m) (𝓡 5) (fun z => G.map (z,(0:E (5-m)))) x v.1) + _ = _ at hh
    rw [hg.mfderiv_eq] at hh
    exact hh
  obtain ⟨h₁,h₂⟩ := T.independent _ _ _ ht
  have hw : w = 0 := (smul_eq_zero.mp h₂).resolve_left ha.ne'
  exact Prod.ext h₁ hw

end Germ

end TwoLink.External.FrameTube
