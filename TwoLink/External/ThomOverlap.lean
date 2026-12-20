module

public import TwoLink.External.ThomOne

/-!
# Normalized primitives on overlaps

Near each point removed from the ambient space, assume there are
arbitrarily small simply connected neighborhoods with path connected
complement of the removed set. A closed one-cochain which is zero on
the open complement then has a unique primitive normalized to vanish
there.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular Set Hur
open Path.Homotopic.Quotient renaming mk → pathClass

variable {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]
    {U V O : Set Y} {b : Simplex 1 Y → A}

def Regular (O : Set Y) : Prop :=
  IsOpen O ∧ ∀ x, x ∉ O → ∀ U : Set Y, IsOpen U → x ∈ U →
    ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSimplyConnected V ∧ IsPathConnected (V ∩ O)

theorem edge_range {x y : Y} (p : Path x y) : range (edge p) = range p := by
  refine Subset.antisymm (range_comp_subset_range Convexity.StdSimplex.homeomorphI p) ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_,edge_interval p t⟩

theorem regular_path (h : Regular O) (ho : IsOpen U) {x : Y} (hx : x ∈ U) :
    ∃ y ∈ O, JoinedIn U x y := by
  by_cases he : x ∈ O
  · exact ⟨x,he,JoinedIn.refl hx⟩
  obtain ⟨V,_,hv,hs,hc,hp⟩ := h.2 x he U ho hx
  obtain ⟨y,hy⟩ := hp.nonempty
  exact ⟨y,hy.2,(hc.isPathConnected.joinedIn _ hv _ hy.1).mono hs⟩

theorem OneOn.normal_near (hb : OneOn b U) (h : Regular O)
    (hv : ∀ e : Simplex 1 Y, range e ⊆ U ∩ O → b e = 0)
    (ho : IsOpen U) {x : Y} (hx : x ∈ U) :
    ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ t, ExactOn b V t ∧ ∀ y ∈ V ∩ O, t y = 0 := by
  by_cases he : x ∈ O
  · refine ⟨U ∩ O,ho.inter h.1,⟨hx,he⟩,inter_subset_left,0,fun e h => ?_,fun _ _ => rfl⟩
    simp [hv e h,diff]
  obtain ⟨V,ov,hxv,hs,hc,hp⟩ := h.2 x he U ho hx
  have := hc.simplyConnectedSpace
  obtain ⟨t,ht⟩ := (exact_on_iff b V).mpr (hb.mono hs).inc.exact_of_simple
  obtain ⟨z,hz⟩ := hp.nonempty
  refine ⟨V,ov,hxv,hs,fun y => t y - t z,fun e he => ?_,fun y hy => ?_⟩
  · rw [ht e he,diff,diff]
    abel
  obtain ⟨p,hp⟩ := hp.joinedIn _ hz _ hy
  have hsub : range (edge p) ⊆ V ∩ O := by
    rw [edge_range]
    exact range_subset_iff.mpr hp
  have eq := ht (edge p) (hsub.trans inter_subset_left)
  rw [hv _ (hsub.trans (inter_subset_inter hs Subset.rfl)),diff,edge_one,edge_zero] at eq
  exact eq.symm

/-- Uniqueness is pointwise on the domain; there is no restriction on
the arbitrarily extended values outside it. -/
theorem normalized_unique (h : Regular O) (hu : IsOpen U)
    {s t : Y → A} (he : ∀ e : Simplex 1 Y, range e ⊆ U → diff s e = diff t e)
    (hz : ∀ y ∈ U ∩ O, s y = t y) {x : Y} (hx : x ∈ U) : s x = t x := by
  obtain ⟨z,hzO,p,hp⟩ := regular_path h hu hx
  have hp' : range (edge p) ⊆ U := by rw [edge_range]; exact range_subset_iff.mpr hp
  have eq := he _ hp'
  have hzU : z ∈ U := p.target ▸ hp 1
  rw [diff,diff,edge_one,edge_zero,hz _ ⟨hzU,hzO⟩] at eq
  exact sub_right_inj.mp eq

theorem exact_of_local {ι : Type} (hb : OneOn b U) (S : ι → Set Y) (ho : ∀ i, IsOpen (S i))
    (hc : ∀ x ∈ U, ∃ i, x ∈ S i) {t : Y → A} (ht : ∀ i, ExactOn b (S i) t) :
    ExactOn b U t := by
  have h := hb.inc
  have local_eq (i : ι) (x y : U) (p : Path x y)
      (hp : range p ⊆ inc U ⁻¹' S i) :
      h.val (pathClass p) = t y.val - t x.val := by
    change b ((inc U).comp (edge p)) = _
    rw [ht i,diff,ContinuousMap.comp_apply,ContinuousMap.comp_apply,edge_zero,edge_one]
    · rfl
    · rw [← edge_range] at hp
      rintro _ ⟨w,rfl⟩
      exact hp (mem_range_self w)
  intro e he
  obtain ⟨v,rfl⟩ := lift_map (f := inc U) Topology.IsEmbedding.subtypeVal e
    (he.trans (inc_range U).symm.subset)
  have hv := path_induction (fun i => inc U ⁻¹' S i)
    (fun i => (ho i).preimage (inc U).continuous) (fun x => hc x.val x.property)
    (fun x y p => h.val p = t y.val - t x.val) local_eq
    (fun _ _ _ u v hu hv => by rw [h.val_trans,hu,hv]; abel) (along v)
  change b ((inc U).comp (edge (along v))) = _ at hv
  rw [edge_along] at hv
  exact hv

theorem OneOn.normalized (hb : OneOn b U) (h : Regular O)
    (hv : ∀ e : Simplex 1 Y, range e ⊆ U ∩ O → b e = 0) (ho : IsOpen U) :
    ∃ t, ExactOn b U t ∧ ∀ y ∈ U ∩ O, t y = 0 := by
  choose S oS hS sS r hr zr using
    fun x : U => hb.normal_near h hv ho x.property
  have eq (x z : U) (hz : z.val ∈ S x) : r z z.val = r x z.val := by
    apply normalized_unique h ((oS z).inter (oS x)) _ _ (show z.val ∈ _ from ⟨hS z,hz⟩)
    · intro e he
      rw [← hr z _ (he.trans inter_subset_left),← hr x _ (he.trans inter_subset_right)]
    · rintro y ⟨⟨hy,hx⟩,hyO⟩
      rw [zr z _ ⟨hy,hyO⟩,zr x _ ⟨hx,hyO⟩]
  let t : Y → A := Function.extend (Subtype.val : U → Y) (fun z => r z z.val) 0
  have et (x : U) {y : Y} (hy : y ∈ S x) : t y = r x y := by
    let z : U := ⟨y,sS x hy⟩
    exact (Subtype.val_injective.extend_apply (fun z : U => r z z.val) 0 z).trans (eq x z hy)
  refine ⟨t,exact_of_local hb S oS (fun x hx => ⟨⟨x,hx⟩,hS _⟩) ?_,fun y hy => ?_⟩
  · intro x e he
    rw [hr x _ he,diff,diff,et x (he (mem_range_self (.single 1))),
      et x (he (mem_range_self (.single 0)))]
  · let x : U := ⟨y,hy.1⟩
    exact (et x (hS x)).trans (zr x y ⟨hS x,hy.2⟩)

end TwoLink.External.Thom
