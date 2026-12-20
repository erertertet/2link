module

public import TwoLink.External.CapEndsJoin
public import TwoLink.External.SingularCollar

/-!
# Attaching maps for the two ends of a cobordism

The collar chart is used on t < 1. At all points of the original
region in this chart the Euclidean radius is at least one, with equality
exactly at the boundary. This inequality supplies the separation
condition for a cap at either end.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.CapEnds

open Set TopologicalSpace Topology Manifold Ambient Singular.Collar
open scoped ContDiff Manifold

local instance : Nonempty (Sphere 4) := ⟨SurgerySpace.pole 4⟩

variable (V : Cobordism (Sphere 4))

def body : Opens V.Y := ⟨extended V,open_extended V⟩

instance body_nonempty : Nonempty (body V) :=
  ⟨⟨V.incoming.c (SurgerySpace.pole 4,0),Or.inr (Or.inl ⟨_,rfl⟩)⟩⟩

instance body_smooth : IsManifold (𝓡 5) ∞ (body V) := by
  have := V.smooth
  infer_instance

structure Side where
  c : EndCollar (Sphere 4) V.region
  other : EndCollar (Sphere 4) V.region
  description : extended V = interior V.region ∪ (range c.c ∪ range other.c)
  disjoint : Disjoint (range c.c) (range other.c)
  boundary : ∀ x, c.c (x,0) ∈ frontier V.region

def bottom : Side V where
  c := V.incoming
  other := V.outgoing
  description := rfl
  disjoint := V.separate
  boundary x := by rw [V.boundary]; exact Or.inl ⟨x,rfl⟩

def top : Side V where
  c := V.outgoing
  other := V.incoming
  description := by rw [extended,union_comm (range V.incoming.c)]
  disjoint := V.separate.symm
  boundary x := by rw [V.boundary]; exact Or.inr ⟨x,rfl⟩

namespace Side
variable {V} (D : Side V)

lemma mem (p : cylinder) : D.c.c p ∈ body V := by
  change D.c.c p ∈ extended V
  rw [D.description]
  exact Or.inr (Or.inl ⟨p,rfl⟩)

def incl := (body V).openPartialHomeomorphSubtypeCoe (body_nonempty V)

def chart : OpenPartialHomeomorph (body V) (E 5) :=
  (incl (V := V)).trans ((coords V D.c).trans coordinates)

theorem source {x : body V} :
    x ∈ D.chart.source ↔ ∃ p : cylinder, D.c.c p = x.val ∧ p.2 < 1 := by
  constructor
  · intro hx
    have hs : x.val ∈ (coords V D.c).source := hx.2.1
    exact ⟨coords V D.c x.val,(coords V D.c).left_inv hs,hx.2.2⟩
  · rintro ⟨p,he,hp⟩
    refine ⟨mem_univ _,show x.val ∈ (coords V D.c).source from ?_,?_⟩
    · rw [coords_source]
      exact ⟨p,he⟩
    · change (coords V D.c x.val).2 < 1
      rwa [← he,coords_apply]

theorem target (z : E 5) : z ∈ D.chart.target ↔ z ≠ 0 := by
  constructor
  · exact fun hz => hz.1.1
  · intro hz
    refine ⟨⟨hz,mem_univ _⟩,?_⟩
    change D.c.c (cylindrical z) ∈ (incl (V := V)).target
    rw [incl,Opens.openPartialHomeomorphSubtypeCoe_target]
    exact D.mem _

theorem chart_eq {x : body V} {p : cylinder} (he : D.c.c p = x.val) :
    D.chart x = radial p := by
  change radial (coords V D.c x.val) = radial p
  rw [← he,coords_apply]

theorem symm_eq {z : E 5} (hz : z ≠ 0) :
    (D.chart.symm z).val = D.c.c (cylindrical z) := by
  let x : body V := ⟨_,D.mem (cylindrical z)⟩
  have hs : x ∈ D.chart.source :=
    D.source.mpr ⟨_,rfl,cylindrical_lt hz⟩
  have he := D.chart.left_inv hs
  rw [D.chart_eq (p := cylindrical z) rfl,radial_cylindrical hz] at he
  exact congrArg Subtype.val he

theorem smooth : ContMDiffOn (𝓡 5) (𝓡 5) ∞ D.chart D.chart.source := by
  intro x hx
  let _ : ChartedSpace (E 4 × ℝ) cylinder :=
    inferInstanceAs (ChartedSpace (ModelProd (E 4) ℝ) cylinder)
  have hc := D.c.smooth
  rw [← modelWithCornersSelf_prod] at hc
  have hr : x.val ∈ range D.c.c := by rw [← coords_source V D.c]; exact hx.2.1
  have ha : ContMDiffAt (𝓡 5) 𝓘(ℝ,E 4 × ℝ) ∞ (coords V D.c) x.val :=
    OpenImmersion.inverse hc (GP.collar_open D.c) hr
  have hb := radial_smooth (p := coords V D.c x.val) hx.2.2
  unfold model at hb
  rw [← modelWithCornersSelf_prod] at hb
  exact (hb.comp x (ha.comp x (contMDiff_subtypeVal x))).contMDiffWithinAt

theorem inverse : ContMDiffOn (𝓡 5) (𝓡 5) ∞ D.chart.symm D.chart.target := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff (body V) _ _).mp
  apply ((D.c.smooth.contMDiff _).comp z
    (cylindrical_smooth ((D.target z).mp hz))).congr_of_eventuallyEq
  filter_upwards [D.chart.open_target.mem_nhds hz] with w hw
  exact D.symm_eq ((D.target w).mp hw)


theorem outside {x : body V} (hr : x.val ∈ V.region) (hx : x ∈ D.chart.source) :
    1 ≤ ‖D.chart x‖ := by
  obtain ⟨⟨a,t⟩,he,ht⟩ := D.source.mp hx
  rw [D.chart_eq he,norm_radial ht,one_le_inv₀ (sub_pos.mpr ht)]
  exact sub_le_self _ ((D.c.inside a t).mp (he.symm ▸ hr))

theorem strict {x : body V} (hr : x.val ∈ interior V.region) (hx : x ∈ D.chart.source) :
    1 < ‖D.chart x‖ := by
  obtain ⟨⟨a,t⟩,he,ht⟩ := D.source.mp hx
  rw [D.chart_eq he,norm_radial ht,one_lt_inv₀ (sub_pos.mpr ht)]
  apply sub_lt_self
  have h : 0 ≤ t := (D.c.inside a t).mp (he.symm ▸ interior_subset hr)
  apply h.lt_of_ne
  rintro rfl
  exact (D.boundary a).2 (he.symm ▸ hr)

theorem off {x : body V} (hr : x.val ∉ V.region) (hc : x.val ∈ range D.c.c) :
    x ∈ D.chart.source ∧ D.chart x ∈ Metric.closedBall 0 1 := by
  obtain ⟨⟨a,t⟩,he⟩ := hc
  have ht : t < 0 := lt_of_not_ge fun h => hr (he ▸ (D.c.inside a t).mpr h)
  have ht' : ((a,t) : cylinder).2 < 1 := ht.trans zero_lt_one
  refine ⟨D.source.mpr ⟨_,he,ht'⟩,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,D.chart_eq he,norm_radial ht']
  exact inv_le_one_of_one_le₀ (by change (1:ℝ) ≤ 1-t; linarith)

theorem apart (x : body V) (hx : x ∉ D.chart.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ D.chart.source → 1 ≤ ‖D.chart y‖ := by
  have h : x.val ∈ interior V.region ∪ range D.other.c := by
    have hm : x.val ∈ extended V := x.property
    rw [D.description] at hm
    rcases hm with hi|⟨⟨a,t⟩,he⟩|ho
    · exact Or.inl hi
    · have ht : 1 ≤ t := le_of_not_gt fun ht => hx (D.source.mpr ⟨_,he,ht⟩)
      exact Or.inl (he ▸ GP.collar_interior D.c a (zero_lt_one.trans_le ht))
    · exact Or.inr ho
  have ho : IsOpen (interior V.region ∪ range D.other.c) :=
    isOpen_interior.union (GP.collar_open D.other).isOpen_range
  refine ⟨_,(ho.preimage continuous_subtypeVal).mem_nhds h,?_⟩
  intro y hy hs
  apply D.outside _ hs
  rcases hy with hi|hc
  · exact interior_subset hi
  · obtain ⟨p,he,_⟩ := D.source.mp hs
    exact (Set.disjoint_left.mp D.disjoint ⟨p,he⟩ hc).elim

def attach : Attachment (body V) where
  e := D.chart
  target := D.target
  apart := D.apart
  smooth := D.smooth
  inverse := D.inverse

theorem join (p : cylinder) (hp : p.2 < 1) :
    D.attach.keep ⟨D.c.c p,D.mem p⟩ = D.attach.cap (radial p) :=
  D.attach.glue.mpr ⟨D.source.mpr ⟨p,rfl,hp⟩,D.chart_eq (p := p) rfl⟩

end Side

theorem separate :
    Disjoint (bottom V).attach.e.source (top V).attach.e.source := by
  refine Set.disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨p,hp,_⟩ := (bottom V).source.mp hx
  obtain ⟨q,hq,_⟩ := (top V).source.mp hy
  exact Set.disjoint_left.mp V.separate ⟨p,hp⟩ ⟨q,hq⟩

end TwoLink.External.CapEnds
