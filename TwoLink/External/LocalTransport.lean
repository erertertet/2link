module

public import TwoLink.External.VKExtension
public import TwoLink.External.LocalOne

/-!
# Transport and edge values near the diagonal

Paths contained in a small simply connected neighborhood have a unique
homotopy class for their endpoints. Choosing paths with near-minimal
radius therefore gives well-defined local values, even when the chart
radii have no uniform positive lower bound. Subdivision proves uniqueness
of transport from those values.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External

open Set Filter Topology
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup

namespace VK.Transport

variable {X Y G H : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]

def map (T : VK.Transport X G) (φ : G →* H) : VK.Transport X H where
  val p := φ (T.val p)
  refl x := by rw [T.refl,map_one]
  trans p q := by rw [T.trans,map_mul]
  homotopic h := by rw [T.homotopic h]

def pull (T : VK.Transport X G) (f : C(Y,X)) : VK.Transport Y G where
  val p := T.val (p.map f.continuous)
  refl x := T.refl (f x)
  trans p q := by rw [Path.map_trans,T.trans]
  homotopic h := T.homotopic (h.map f)

def gauge (T : VK.Transport X G) (l : X → G) : VK.Transport X G where
  val {x y} p := l y * T.val p * (l x)⁻¹
  refl x := by rw [T.refl,mul_one,mul_inv_cancel]
  trans p q := by rw [T.trans]; group
  homotopic h := by rw [T.homotopic h]

theorem symm (T : VK.Transport X G) {x y : X} (p : Path x y) :
    T.val p.symm = (T.val p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← T.trans, T.homotopic (Path.Homotopic.trans_symm p),T.refl]

theorem realize [PathConnectedSpace X] {x : X} (φ : FundamentalGroup X x →* G) :
    ∃ T : VK.Transport X G, ∀ g, T.representation x g = φ g := by
  classical
  let r (y : X) : Path x y := if h : x = y then h ▸ Path.refl x
    else PathConnectedSpace.somePath x y
  have hr : r x = Path.refl x := by simp [r]
  refine ⟨ofBased r φ,fun g => ?_⟩
  change (ofBased r φ).classVal g.toPath = φ (fromPath g.toPath)
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  rw [← hp]
  change (ofBased r φ).val p = _
  rw [ofBased_loop,hr,show fromPath (pathClass (Path.refl x)) = 1 from rfl,
    map_one,inv_one,one_mul,mul_one]

/-- Lift the monodromy at one point and choose lifts of paths out of it.
The resulting transport projects to the original on all paths. -/
theorem lift [PathConnectedSpace X] (T : VK.Transport X G) (x : X)
    (π : H →* G) (hπ : Function.Surjective π) (ψ : FundamentalGroup X x →* H)
    (hψ : ∀ g, π (ψ g) = T.representation x g) :
    ∃ S : VK.Transport X H, ∀ {a b : X} (p : Path a b), π (S.val p) = T.val p := by
  let r := PathConnectedSpace.somePath x
  choose l hl using fun a => hπ (T.val (r a))
  refine ⟨(ofBased r ψ).gauge l,?_⟩
  intro a b p
  change π (l b * ψ (FiniteCover.close (r a) (r b) (pathClass p)) * (l a)⁻¹) = _
  rw [map_mul,map_mul,map_inv,hl,hl,hψ]
  change T.val (r b) * T.val (((r a).trans p).trans (r b).symm) * (T.val (r a))⁻¹ = _
  rw [T.trans,T.trans,T.symm]
  group

end VK.Transport

namespace LocalCochain

section

variable {X Y G H : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]
    {T S : VK.Transport X G} {a : X → X → G}

lemma Integrates.map (ha : Integrates T a) (φ : G →* H) :
    Integrates (T.map φ) (fun x y => φ (a x y)) := by
  intro p
  obtain ⟨U,hU,h⟩ := ha p
  exact ⟨U,hU,fun q hq => congrArg φ (h q hq)⟩

lemma Integrates.pull (ha : Integrates T a) (f : C(Y,X)) :
    Integrates (T.pull f) (fun x y => a (f x) (f y)) := by
  intro p
  obtain ⟨U,hU,h⟩ := ha (f p)
  exact ⟨_,f.continuous.continuousAt.preimage_mem_nhds hU,fun q hq =>
    h (q.map f.continuous) (range_subset_iff.mpr (fun t => hq ⟨t,rfl⟩))⟩

lemma Integrates.gauge (ha : Integrates T a) (l : X → G) :
    Integrates (T.gauge l) (fun x y => l y * a x y * (l x)⁻¹) := by
  intro p
  obtain ⟨U,hU,h⟩ := ha p
  refine ⟨U,hU,?_⟩
  intro x y q hq
  change l y * T.val q * (l x)⁻¹ = _
  rw [h q hq]

lemma Integrates.flat [LocallyPathConnectedSpace X] (ha : Integrates T a) : Flat a := by
  intro p
  obtain ⟨U,hU,h⟩ := ha p
  obtain ⟨V,hV,v⟩ := local_join hU
  refine ⟨V,hV,fun x hx y hy z hz => ?_⟩
  obtain ⟨r,hr⟩ := v x hx y hy
  obtain ⟨s,hs⟩ := v y hy z hz
  rw [← h r hr, ← h s hs, ← T.trans]
  exact h _ (by rw [Path.trans_range]; exact union_subset hr hs)

theorem Integrates.unique {d : X → X → G} (ha : Integrates T a) (hd : Integrates S d)
    (eq : ∀ p, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, a x y = d x y)
    {x y : X} (p : Path x y) : T.val p = S.val p := by
  choose U hU hu using ha
  choose V hV hv using hd
  choose W hW hw using eq
  refine path_induction (fun t => interior (U t ∩ V t ∩ W t)) (fun _ => isOpen_interior)
    (fun t => ⟨t,mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem (hU t) (hV t)) (hW t))⟩)
    (fun _ _ q => T.classVal q = S.classVal q) ?_ ?_ p
  · intro t u v q hq
    have k := hq.trans interior_subset
    have h := subset_inter_iff.mp (subset_inter_iff.mp k).1
    change T.val q = S.val q
    rw [hu t q h.1,hv t q h.2]
    exact hw t _ (k ⟨0,q.source⟩).2 _ (k ⟨1,q.target⟩).2
  · intro u v w r s hr hs
    obtain ⟨f,rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
    obtain ⟨g,rfl⟩ := Path.Homotopic.Quotient.mk_surjective s
    rw [← Path.Homotopic.Quotient.mk_trans]
    change T.val f = S.val f at hr
    change T.val g = S.val g at hs
    change T.val (f.trans g) = S.val (f.trans g)
    rw [T.trans,S.trans,hr,hs]

end

variable {X G : Type} [MetricSpace X] [PathConnectedSpace X] [Group G]

private theorem short_path (x y : X) :
    ∃ p : Path x y, ∀ r : ℝ, JoinedIn (Metric.ball x r) x y →
      range p ⊆ Metric.ball x (2*r) := by
  by_cases h : x = y
  · subst y
    refine ⟨Path.refl x, fun r hr => ?_⟩
    have hpos : 0 < r := by simpa using hr.source_mem
    simpa using (show x ∈ Metric.ball x (2*r) from Metric.mem_ball_self (by positivity))
  let A := {r : ℝ | JoinedIn (Metric.ball x r) x y}
  by_cases hA : A.Nonempty
  · have lb : dist y x ∈ lowerBounds A :=
      fun _ hr => (Metric.mem_ball.mp (show JoinedIn _ _ _ from hr).target_mem).le
    have pos : 0 < sInf A := (dist_pos.mpr (Ne.symm h)).trans_le (le_csInf hA lb)
    obtain ⟨r,⟨p,hp⟩,hr⟩ := exists_lt_of_csInf_lt hA (show sInf A < 2 * sInf A by linarith)
    refine ⟨p, fun s hs => range_subset_iff.mpr (fun t => Metric.mem_ball.mpr ?_)⟩
    exact (Metric.mem_ball.mp (hp t)).trans_le
      (hr.le.trans (mul_le_mul_of_nonneg_left (csInf_le ⟨_,lb⟩ hs) (by norm_num)))
  exact ⟨PathConnectedSpace.somePath x y, fun r hr => (hA ⟨r,hr⟩).elim⟩

theorem edges [LocallyPathConnectedSpace X]
    (chart : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected U)
    (T : VK.Transport X G) : ∃ a, Integrates T a := by
  choose path bound using (short_path (X := X))
  refine ⟨fun x y => T.val (path x y),fun p => ?_⟩
  obtain ⟨U,hu,hp,hU⟩ := chart p
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hu p hp
  have hball := Metric.ball_mem_nhds p (show 0 < r / 8 by positivity)
  obtain ⟨W,hW,hw⟩ := local_join hball
  refine ⟨W ∩ Metric.ball p (r / 8), inter_mem hW hball,?_⟩
  intro x y γ hγ
  have hx := hγ ⟨0,γ.source⟩
  have hy := hγ ⟨1,γ.target⟩
  have hxp := Metric.mem_ball.mp hx.2
  obtain ⟨q,hq⟩ := hw _ hx.1 _ hy.1
  have hj : JoinedIn (Metric.ball x (r / 4)) x y := by
    refine ⟨q,fun t => Metric.mem_ball.mpr ?_⟩
    have h := Metric.mem_ball.mp (hq ⟨t,rfl⟩)
    linarith [dist_triangle (q t) p x, dist_comm p x]
  apply T.homotopic
  apply Path.Homotopic.Quotient.eq.mp
  apply paths_in_chart hU
  · exact hγ.trans (inter_subset_right.trans ((Metric.ball_subset_ball (by linarith)).trans hsub))
  intro u hu
  have hux := Metric.mem_ball.mp (bound _ _ _ hj hu)
  exact hsub (Metric.mem_ball.mpr (by linarith [dist_triangle u x p]))

end LocalCochain
end TwoLink.External
