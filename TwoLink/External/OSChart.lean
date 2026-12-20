module

public import TwoLink.External.OSRead
public import TwoLink.External.OSIterated

/-!
# Ordered charts from finite residual coefficients

For a fixed order retain the elements whose homogeneous coefficients
are finite over the kernel. Their individual group coefficients give
the additive functionals of an ordered chart. The support of a product
is controlled by both convolutions, over the grading group and within
each finite coefficient.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function OrderedSeries Ordered

variable {p : ℕ} {G Q D : Type} [Group G] [CommGroup Q] [LinearOrder Q]
  [MulLeftMono Q] [MulRightMono Q] [DivisionRing D] {H V : Subgroup G} [V.Normal]
  {r : Realization p G D} {π : H →* Q}

def chartRing (hl : r.Linnell) (π : H →* Q) (hk : kernel π = V) : Subring D where
  carrier := {a | a ∈ r.divClosure H ∧ ((ordinary r V).layers π hk).Has (expand r π a)}
  zero_mem' := by
    refine ⟨Subfield.zero_mem _,?_⟩
    rw [expand_zero hl]
    exact fun _ => AddSubgroup.zero_mem _
  one_mem' := by
    refine ⟨Subfield.one_mem _,?_⟩
    rw [expand_one hl]
    exact Layers.one_has _
  add_mem' {_ _} ha hb := by
    refine ⟨Subfield.add_mem _ ha.1 hb.1,?_⟩
    rw [expand_add hl π ha.1 hb.1]
    exact ha.2.add hb.2
  mul_mem' {_ _} ha hb := by
    refine ⟨Subfield.mul_mem _ ha.1 hb.1,?_⟩
    rw [expand_mul hl π ha.1 hb.1]
    exact ha.2.mul hb.2
  neg_mem' {_} ha := by
    refine ⟨Subfield.neg_mem _ ha.1,?_⟩
    rw [expand_neg hl π ha.1]
    exact ha.2.neg

lemma chart_contains (hl : r.Linnell) (hk : kernel π = V) (c : ZMod p) (g : H) :
    r.k c * r.ρ g ∈ chartRing hl π hk := by
  refine ⟨Subfield.mul_mem _ (scalar_mem _ _ _) (rho_mem _ g.property),?_⟩
  rw [expand_monomial hl]
  refine Layers.mon_has _ (Or.inr ⟨g,rfl,?_⟩)
  rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  exact finite_scalar _ _ _

variable {hl : r.Linnell} {hk : kernel π = V}

lemma chart_tag (a : chartRing hl π hk) (q : Q) :
    (ordinary r V).Tag π q ((expand r π a).val q) := a.property.2 q

lemma chart_term (a : chartRing hl π hk) (q : Q) :
    (expand r π a).val q ∈ finiteRing r H := finite_term hk (chart_tag a q)

variable [Fact p.Prime]

def chartValue (hl : r.Linnell) (hk : kernel π = V) (h : H) :
    chartRing hl π hk →+ ZMod p :=
  AddMonoidHom.mk' (fun b => read r ((expand r π (b : D)).val (π h)) h) (by
    intro a b
    rw [Subring.coe_add,expand_add hl π a.property.1 b.property.1]
    exact read_add hl (chart_term a _) (chart_term b _) _)

lemma chart_one (hl : r.Linnell) (hk : kernel π = V) (h : H) :
    chartValue hl hk h 1 = if h = 1 then 1 else 0 := by
  change read r ((expand r π 1).val (π h)) h = _
  rw [expand_one hl]
  change read r ((mon 1 (1 : D)).val (π h)) h = _
  rw [coeff_mon]
  by_cases e : π h = 1
  · rw [ite_eq_left e,read_one hl]
    have he : (h : G) = 1 ↔ h = 1 := ⟨fun t => Subtype.ext t, fun e => by rw [e]; rfl⟩
    simp only [he]
  have hn : h ≠ 1 := by rintro rfl; exact e (map_one _)
  rw [ite_eq_right e,read_zero hl,ite_eq_right hn]

lemma chart_shift (h : H) (b : chartRing hl π hk) (c : ZMod p) (g : H) :
    chartValue hl hk h (b * ⟨_,chart_contains hl hk c g⟩) = chartValue hl hk (h*g⁻¹) b * c := by
  change read r ((expand r π ((b : D) * (r.k c * r.ρ g))).val (π h)) h =
    read r ((expand r π b).val (π (h*g⁻¹))) (↑(h*g⁻¹) : G) * c
  have hg : r.k c * r.ρ g ∈ r.divClosure H :=
    Subfield.mul_mem _ (scalar_mem _ _ _) (rho_mem _ g.property)
  rw [expand_mul hl π b.property.1 hg,expand_monomial hl,coeff_mul_mon,map_mul,map_inv,
    read_shift hl (chart_term b _) _ _ _]
  rfl

lemma chart_detects (a : chartRing hl π hk) (q : Q) :
    (expand r π a).val q ≠ 0 ↔ ∃ h, chartValue hl hk h a ≠ 0 ∧ π h = q := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := read_nonzero hl (chart_term a q) h
    obtain ⟨x,rfl,hx⟩ := read_term hl hk (chart_tag a q) hg
    refine ⟨x,?_,hx⟩
    change read r ((expand r π a).val (π x)) x ≠ 0
    rwa [hx]
  rintro ⟨h,hh,rfl⟩ hz
  apply hh
  change read r ((expand r π a).val (π h)) h = 0
  rw [hz,read_zero hl]

lemma chart_fibre (a : chartRing hl π hk) (q : Q) :
    {h | chartValue hl hk h a ≠ 0 ∧ π h = q}.Finite := by
  have he := (read_finite hl (chart_term a q)).preimage
    (show Set.InjOn H.subtype _ from H.subtype_injective.injOn)
  apply he.subset
  rintro h ⟨hh,rfl⟩
  exact hh

lemma chart_mul (a b : chartRing hl π hk) (h : H) (hn : chartValue hl hk h (a*b) ≠ 0) :
    ∃ u v, chartValue hl hk u a ≠ 0 ∧ chartValue hl hk v b ≠ 0 ∧ u*v = h := by
  let x := expand r π a
  let y := expand r π b
  let S := OrderedSeries.finite x y (π h)
  change read r ((expand r π ((a : D)*b)).val (π h)) h ≠ 0 at hn
  rw [expand_mul hl π a.property.1 b.property.1,OrderedSeries.coeff_mul,
    finsum_eq_sum_of_support_subset _ (s := S.toFinset) (fun _ t => S.mem_toFinset.mpr t),
    read_sum hl _ _ (fun q _ =>
      (finiteRing r H).mul_mem (chart_term a _) (chart_term b _))] at hn
  obtain ⟨q,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨u,v,hu,hv,eq⟩ := read_mul hl (chart_term a _) (chart_term b _) he
  obtain ⟨w,rfl,hw⟩ := read_term hl hk (chart_tag a _) hu
  obtain ⟨z,rfl,hz⟩ := read_term hl hk (chart_tag b _) hv
  refine ⟨w,z,?_,?_,Subtype.ext eq⟩
  · change read r ((expand r π a).val (π w)) w ≠ 0
    rwa [hw]
  change read r ((expand r π b).val (π z)) z ≠ 0
  rwa [hz]

omit [Fact p.Prime] in
lemma chart_fraction (a : chartRing hl π hk) : RightFraction (expand r π a).val := by
  obtain ⟨x,y,hy,he⟩ := Crossed.clear hl π a.property.1
  exact ⟨Crossed.coeff x,Crossed.coeff y,fun e => hy (Crossed.ext fun q =>
    congrArg (fun f : Q →₀ D => f q) e),clear_expansion hl π a.property.1 x y he⟩

def chart (hl : r.Linnell) (hk : kernel π = V)
    {L : List (Character Q)} {rev : Bool} (cmp : ∀ u v, Before L rev u v ↔ u < v) :
    Chart r π L rev where
  L := chartRing hl π hk
  inside a := a.property.1
  contains := chart_contains hl hk
  valAt := chartValue hl hk
  unit := chart_one hl hk
  shift := chart_shift
  mul := chart_mul
  fibre := chart_fibre
  coeff a := (expand r π a).val
  detects := chart_detects
  ordered a := by
    rw [show Before L rev = (· < ·) from funext fun u => funext fun v => propext (cmp u v)]
    exact (OrderedSeries.ordered _).isWF
  ore := chart_fraction

end TwoLink.Algebra.Published.OS
