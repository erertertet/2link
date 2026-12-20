module

public import TwoLink.External.EngulfHomSide
public import TwoLink.External.EngulfBall

/-!
# Relative coordinate patches for the plate homotopy

Each patch has a compact domain, a smooth cutoff, and an entire Euclidean
cell in the target. A finite open constraint keeps the graph inside the
prescribed target cells through all subsequent perturbations.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Metric Function Filter
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

def Meets (Ω : Set (D × X)) (H : D → X) : Prop := ∀ x, (x,H x) ∈ Ω

structure Patch (D X : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace (E 5) X] where
  cell : Cell X
  K : Set D
  b : D → ℝ
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ b
  vanishes : ∀ x ∉ K, b x = 0
  bounds : ∀ x, b x ∈ Icc 0 1

namespace Patch

variable (P : Patch D X)

def core := interior {x | P.b x = 1}

def constraint : Set (D × X) := {q | q.1 ∈ P.K → q.2 ∈ range P.cell.map}

lemma open_constraint : IsOpen P.constraint := by
  have he : P.constraint =
      Prod.fst ⁻¹' P.Kᶜ ∪ Prod.snd ⁻¹' range P.cell.map := by
    ext q
    exact imp_iff_not_or
  rw [he]
  exact (P.compact.isClosed.isOpen_compl.preimage continuous_fst).union
    (P.cell.open_range.preimage continuous_snd)

variable {H : D → X} {Ω : Set (D × X)}

def coord (H : D → X) := P.cell.inv ∘ H

lemma coord_cont (h : Continuous H) (hc : Meets P.constraint H) (x : D) (hx : x ∈ P.K) :
    ContinuousAt (P.coord H) x :=
  (P.cell.inv_diff (show H x ∈ range P.cell.map from hc x hx)).1.continuousAt.comp
    (f := H) h.continuousAt

open Classical in
def shift (H : D → X) (w : D → E 5) (x : D) : X :=
  if H x ∈ range P.cell.map then P.cell.map (P.coord H x + w x) else H x

lemma shift_in {x : D} (hx : H x ∈ range P.cell.map) (w : D → E 5) :
    P.shift H w x = P.cell.map (P.coord H x + w x) := by simp [shift,hx]

lemma shift_out {x : D} {w : D → E 5} (h : w x = 0) : P.shift H w x = H x := by
  by_cases hx : H x ∈ range P.cell.map
  · rw [P.shift_in hx,h,add_zero]
    exact P.cell.right hx
  simp [shift,hx]

lemma shift_germ (h : Continuous H) (hc : Meets P.constraint H) {x : D} (hx : x ∈ P.K)
    (w : D → E 5) :
    P.shift H w =ᶠ[𝓝 x] P.cell.map ∘ (P.coord H + w) := by
  filter_upwards [(P.cell.open_range.preimage h).mem_nhds (hc x hx)] with y hy
  exact P.shift_in hy _

lemma off_germ {x : D} (hx : x ∉ P.K) {w : D → E 5} (hw : ∀ x ∉ P.K, w x = 0) :
    P.shift H w =ᶠ[𝓝 x] H := by
  filter_upwards [P.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact P.shift_out (hw y hy)

lemma tolerance (h : Continuous H) (hc : Meets P.constraint H)
    (ho : IsOpen Ω) (hm : Meets Ω H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : D → E 5, (∀ x ∉ P.K, w x = 0) →
      (∀ x ∈ P.K, ‖w x‖ < δ) → Meets Ω (P.shift H w) := by
  let U := (fun q : D × E 5 => (q.1,P.cell.map (P.coord H q.1 + q.2))) ⁻¹' Ω
  have hi : P.K ×ˢ ({0} : Set (E 5)) ⊆ interior U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    have ht : ContinuousAt (fun q : D × E 5 =>
        (q.1,P.cell.map (P.coord H q.1 + q.2))) (x,0) :=
      continuousAt_fst.prodMk (P.cell.continuous.continuousAt.comp
        (((P.coord_cont h hc x hx).comp (f := Prod.fst) (x := (x,(0:E 5))) continuousAt_fst).add continuousAt_snd))
    have hu : (x,P.cell.map (P.coord H x + 0)) ∈ Ω := by
      rw [add_zero,coord,comp_apply,P.cell.right (show H x ∈ range P.cell.map from hc x hx)]
      exact hm x
    exact mem_interior_iff_mem_nhds.mpr (ht.preimage_mem_nhds (ho.mem_nhds hu))
  obtain ⟨A,B,_,hb,ha,hb',hs⟩ :=
    generalized_tube_lemma P.compact isCompact_singleton isOpen_interior hi
  obtain ⟨δ,hδ,hδ'⟩ := Metric.isOpen_iff.mp hb _ (hb' (mem_singleton _))
  refine ⟨δ,hδ,?_⟩
  intro w hw hsmall x
  by_cases hx : x ∈ P.K
  · rw [P.shift_in (show H x ∈ range P.cell.map from hc x hx)]
    have hy : w x ∈ B := hδ' (by rw [mem_ball,dist_zero_right]; exact hsmall x hx)
    exact show (x,w x) ∈ U from interior_subset (hs ⟨ha hx,hy⟩)
  rw [P.shift_out (hw x hx)]
  exact hm x

variable [FiniteDimensional ℝ D] [IsManifold (𝓡 5) ∞ X]

theorem at_point {V : Set D} (hV : IsOpen V) (h : Continuous H) (x : D) (hx : x ∈ V) :
    ∃ P : Patch D X, P.K ⊆ V ∧ x ∈ P.core ∧ Meets P.constraint H := by
  obtain ⟨e,he⟩ := exists_cell (H x)
  have he' : x ∈ H ⁻¹' range e.map := ⟨0,he⟩
  obtain ⟨K,b,hK,hs,hb,hi,hz,hr⟩ := RelativeSmooth.cutoff (isCompact_singleton (x := x))
    (hV.inter (e.open_range.preimage h)) (singleton_subset_iff.mpr ⟨hx,he'⟩)
  exact ⟨⟨e,K,b,hK,hb,hz,hr⟩,fun _ h => (hs h).1,hi (mem_singleton _),fun _ h => (hs h).2⟩

theorem cover {V L : Set D} (hV : IsOpen V) (hL : IsCompact L) (hl : L ⊆ V)
    (h : Continuous H) (ho : IsOpen Ω) (hm : Meets Ω H) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Patch D X) (U : Set (D × X)),
      IsOpen U ∧ Meets U H ∧ U ⊆ Ω ∧
      (∀ i, (P i).K ⊆ V) ∧ (∀ i, U ⊆ (P i).constraint) ∧
      L ⊆ ⋃ i, (P i).core := by
  classical
  choose P hP hp hc using fun x : L => at_point hV h x.val (hl x.property)
  have hh : L ⊆ ⋃ x, (P x).core := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp _⟩
  obtain ⟨S,hS⟩ := hL.elim_finite_subcover _ (fun _ => isOpen_interior) hh
  let U := Ω ∩ ⋂ i : S, (P i.val).constraint
  refine ⟨S,inferInstance,fun i => P i.val,U,
    ho.inter (isOpen_iInter_of_finite fun i => (P i.val).open_constraint),
    fun x => ⟨hm x,mem_iInter.mpr fun _ => hc _ x⟩,inter_subset_left,
    fun i => hP _,fun i _ h => mem_iInter.mp h.2 i,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨hy,hx'⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨⟨y,hy⟩,hx'⟩

end Patch

end TwoLink.External.Engulf.Sweep
