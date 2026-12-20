module

public import TwoLink.External.MorseCritical

/-!
# Uniform control of smooth parameter families on compact sets
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Function Set Filter Metric Manifold

variable {n : ℕ} {X T : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

structure Family (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X]
    (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] where
  map : T → X → ℝ
  smooth : ∀ t, Smooth n (map t)
  joint : ∀ p z, z ∈ (chart n p).target → ∀ t,
    ContDiffAt ℝ ∞ (fun q : E n × T => map q.2 ((chart n p).symm q.1)) (z,t)

namespace Family

variable (F : Family n X T) {K : Set X} {x p : X} {z : E n} {t : T}

def grad (p : X) (q : E n × T) := gradient n (F.map q.2) p q.1

lemma grad_smooth (hz : z ∈ (chart n p).target) (t : T) :
    ContDiffAt ℝ ∞ (F.grad p) (z,t) := by
  let H (q : E n × T) (y : E n) := F.map q.2 ((chart n p).symm y)
  have hd : ContDiffAt ℝ ∞ (uncurry H) ((z,t),z) :=
    (F.joint p z hz t).comp ((z,t),z) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact hd.fderiv contDiffAt_fst (by simp)

omit [NormedSpace ℝ T] in
lemma coordinate_tendsto (hx : x ∈ (chart n p).source) (t : T) :
    Tendsto (fun q : T × X => (chart n p q.2,q.1)) (𝓝 (t,x)) (𝓝 (chart n p x,t)) :=
  (((chart n p).continuousAt hx).comp (f := Prod.snd) (x := (t,x)) continuousAt_snd).prodMk_nhds
    continuousAt_fst

lemma continuous : Continuous (uncurry F.map) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  have hx := mem_chart_source (E n) x
  have he := (F.joint x _ ((chart n x).map_source hx) t).continuousAt.tendsto.comp
    (coordinate_tendsto hx t)
  simp only [(chart n x).left_inv hx] at he
  apply he.congr'
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((chart n x).open_source.mem_nhds hx)]
    with y hy
  exact congrArg (F.map y.1) ((chart n x).left_inv hy)

lemma close (hk : IsCompact K) {g : X → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : ∀ x ∈ K, |F.map t x - g x| < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, |F.map s x - g x| < ε := by
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  exact (isOpen_lt (F.continuous.sub (hg.comp continuous_snd)).abs continuous_const).eventually_mem
    (show |F.map t x - g x| < ε from hε x hx)

variable [IsManifold (𝓡 n) ∞ X]

lemma regular (hx : ¬Critical n (F.map t) x) :
    ∀ᶠ y in 𝓝 (t,x), ¬Critical n (F.map y.1) y.2 := by
  have hm := mem_chart_source (E n) x
  have hn : F.grad x (chart n x x,t) ≠ 0 := fun h => hx ((critical_iff (F.smooth t) hm).mpr h)
  have ht := (F.grad_smooth ((chart n x).map_source hm) t).continuousAt.tendsto.comp
    (coordinate_tendsto hm t)
  filter_upwards [ht.eventually (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hn),
    continuousAt_snd.preimage_mem_nhds ((chart n x).open_source.mem_nhds hm)] with y hy hu
  exact fun h => hy ((critical_iff (F.smooth y.1) hu).mp h)

lemma avoid (hk : IsCompact K) (hr : ∀ x ∈ K, ¬Critical n (F.map t) x) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ¬Critical n (F.map s) x :=
  hk.eventually_forall_of_forall_eventually fun _ hx => F.regular (hr _ hx)

end Family
end TwoLink.External.Morse
