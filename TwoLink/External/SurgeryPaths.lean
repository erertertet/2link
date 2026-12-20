module

public import TwoLink.External.VKExtension

/-!
# Path lifting up to homotopy for an open cover

If U and V have path connected intersection, removing the part of V
outside U preserves path connectivity. When V is simply connected,
the central inclusion surjects on the fundamental group. The proof
closes small paths using paths from a single point of the overlap.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.PathCover

open Set Topology Function FundamentalGroup FiniteCover
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped Classical unitInterval

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
  {U V : Set X} {u : C(A,X)}

theorem remove [PathConnectedSpace X] (hu : IsOpen U) (hv : IsOpen V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V) (hw : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨a,ha,hb⟩ := hw.nonempty
  let r (x : X) := if x ∈ U then x else a
  have stay {x : X} (h : x ∈ U) : r x = x := ite_eq_left h
  have inside {x : X} (h : x ∈ V) : r x ∈ U ∩ V := by
    unfold r
    split
    · exact ⟨by assumption,h⟩
    · exact ⟨ha,hb⟩
  refine ⟨a,ha,fun x hx => ?_⟩
  have h : JoinedIn U (r a) (r x) := by
    apply path_induction (fun i : Bool => if i then U else V)
      (by intro i; split <;> assumption)
      (fun y => (hc y).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩))
      (fun y z _ => JoinedIn U (r y) (r z)) ?_ ?_ (PathConnectedSpace.somePath a x)
    · intro i y z p hp
      cases i
      · exact (hw.joinedIn _ (inside (hp ⟨0,p.source⟩)) _ (inside (hp ⟨1,p.target⟩))).mono
          inter_subset_left
      · rw [stay (hp ⟨0,p.source⟩),stay (hp ⟨1,p.target⟩)]
        exact ⟨p,fun t => hp ⟨t,rfl⟩⟩
    exact fun _ _ _ _ _ h k => h.trans k
  rwa [stay ha,stay hx] at h

theorem connected [PathConnectedSpace X] (hu : IsOpenEmbedding u) (hv : IsOpen V)
    (hc : ∀ x, x ∈ range u ∨ x ∈ V) (hw : IsPathConnected (range u ∩ V)) :
    PathConnectedSpace A := by
  rw [pathConnectedSpace_iff_univ,hu.isEmbedding.isInducing.isPathConnected_iff,image_univ]
  exact remove hu.isOpen_range hv hc hw

theorem loop_image {a : A} (hu : IsEmbedding u) (p : Path (u a) (u a))
    (hp : range p ⊆ range u) :
    fromPath (pathClass p) ∈ (FundamentalGroup.map u a).range := by
  obtain ⟨q,hq⟩ := VK.lift_map hu p.toContinuousMap hp
  let w : Path a a := ⟨q,hu.injective ((DFunLike.congr_fun hq 0).trans p.source),
    hu.injective ((DFunLike.congr_fun hq 1).trans p.target)⟩
  have he : w.map u.continuous = p := Path.ext (funext fun t => DFunLike.congr_fun hq t)
  refine ⟨fromPath (pathClass w),?_⟩
  change fromPath ((pathClass w).map u) = _
  rw [← Path.Homotopic.Quotient.mk_map,he]

theorem tracks (hu : IsPathConnected U) (hv : IsPathConnected V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V) (hw : IsPathConnected (U ∩ V))
    {o : X} (ho : o ∈ U ∩ V) (x : X) :
    ∃ p : Path o x, (x ∈ U → range p ⊆ U) ∧ (x ∈ V → range p ⊆ V) := by
  by_cases hx : x ∈ U
  · by_cases hy : x ∈ V
    · obtain ⟨p,hp⟩ := hw.joinedIn _ ho _ ⟨hx,hy⟩
      exact ⟨p,fun _ => range_subset_iff.mpr fun t => (hp t).1,
        fun _ => range_subset_iff.mpr fun t => (hp t).2⟩
    obtain ⟨p,hp⟩ := hu.joinedIn _ ho.1 _ hx
    exact ⟨p,fun _ => range_subset_iff.mpr hp,fun h => (hy h).elim⟩
  obtain ⟨p,hp⟩ := hv.joinedIn _ ho.2 _ ((hc x).resolve_left hx)
  exact ⟨p,fun h => (hx h).elim,fun _ => range_subset_iff.mpr hp⟩

lemma close_inside {o x y : X} {p : Path o x} {q : Path o y} {r : Path x y}
    (hp : range p ⊆ U) (hq : range q ⊆ U) (hr : range r ⊆ U) :
    range ((p.trans r).trans q.symm) ⊆ U := by
  rw [Path.trans_range,Path.trans_range,Path.symm_range]
  exact union_subset (union_subset hp hr) hq

theorem onto [PathConnectedSpace A] (hu : IsOpenEmbedding u) (hv : IsOpen V)
    (hc : ∀ x, x ∈ range u ∨ x ∈ V) (hw : IsPathConnected (range u ∩ V))
    (hV : IsPathConnected V) {o : X} (ho : o ∈ range u ∩ V)
    (slide : ∀ p : Path o o, range p ⊆ V → ∃ q : Path o o,
      range q ⊆ range u ∧ pathClass p = pathClass q)
    (a : A) : Surjective (FundamentalGroup.map u a) := by
  have hU := isPathConnected_range u.continuous
  obtain ⟨b,hb⟩ := hU.joinedIn _ (mem_range_self a) _ ho.1
  choose t ht using tracks hU hV hc hw ho
  let s := fun x => b.trans (t x)
  let R := (FundamentalGroup.map u a).range
  have inside (p : Path o o) (hp : range p ⊆ range u) :
      close b b (pathClass p) ∈ R := by
    rw [close,← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    exact loop_image hu.isEmbedding _ (close_inside (range_subset_iff.mpr hb)
      (range_subset_iff.mpr hb) hp)
  apply MonoidHom.range_eq_top.mp
  apply top_of_close R (s _)
  intro p
  apply path_induction (fun i : Bool => if i then range u else V)
    (by intro i; split; exact hu.isOpen_range; exact hv)
    (fun y => (hc y).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩))
    (fun x y r => close (s x) (s y) r ∈ R) ?_ ?_ p
  · intro i x y q hq
    unfold s
    rw [close_extend]
    cases i
    · obtain ⟨w,hw,he⟩ := slide _ (close_inside ((ht x).2 (hq ⟨0,q.source⟩))
        ((ht y).2 (hq ⟨1,q.target⟩)) hq)
      rw [he]
      exact inside w hw
    exact inside _ (close_inside ((ht x).1 (hq ⟨0,q.source⟩))
      ((ht y).1 (hq ⟨1,q.target⟩)) hq)
  intro x y z g k hg hk
  rw [close_trans _ (s y)]
  exact R.mul_mem hk hg

theorem surjective [PathConnectedSpace A] (hu : IsOpenEmbedding u) (hv : IsOpen V)
    (hc : ∀ x, x ∈ range u ∨ x ∈ V) (hw : IsPathConnected (range u ∩ V))
    (hV : IsSimplyConnected V) (a : A) : Surjective (FundamentalGroup.map u a) := by
  obtain ⟨o,ho⟩ := hw.nonempty
  apply onto hu hv hc hw hV.isPathConnected ho _ a
  intro p hp
  exact ⟨Path.refl o,by simpa using ho.1,paths_in_chart hV _ _ hp (by simpa using ho.2)⟩

/-- A representation extends if it vanishes on the intersection.
This form also applies to a nonsimply connected attached open set. -/
theorem extend [PathConnectedSpace A] (hu : IsOpenEmbedding u) (hv : IsOpen V)
    (hc : ∀ x, x ∈ range u ∨ x ∈ V) {D : Type} [TopologicalSpace D]
    [PathConnectedSpace D] {w : C(D,A)} (hw : IsEmbedding w)
    (hw' : range w = u ⁻¹' V) {a : A} {d : D} (p : Path (w d) a)
    {G : Type} [Group G] (f : FundamentalGroup A a →* G)
    (h : ∀ g, f (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map w d g)) = 1) :
    ∃ g : FundamentalGroup X (u a) →* G, f = g.comp (FundamentalGroup.map u a) := by
  obtain ⟨r,hr⟩ := VK.overlap_paths (fun _ : Unit => w) (fun _ => hw.injective)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) a d (fun _ => p)
  apply VK.extend_representation hu (V := fun _ : Unit => V) (fun _ => hv)
    (fun y => (hc y).imp_right fun hy => ⟨(),hy⟩) r f
  intro _ q hq
  have hh : range q ⊆ range w := by
    rw [hw']
    exact range_subset_iff.mpr fun t => hq ⟨t,rfl⟩
  obtain ⟨l,rfl⟩ := VK.lift_map hw q hh
  exact VK.overlap_trivial p r (hr ()) f h l

theorem injective [PathConnectedSpace A] (hu : IsOpenEmbedding u) (hv : IsOpen V)
    (hc : ∀ x, x ∈ range u ∨ x ∈ V) (hw : IsSimplyConnected (range u ∩ V))
    (a : A) : Injective (FundamentalGroup.map u a) := by
  let D := ↥(range u ∩ V)
  let i : C(D,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  have : SimplyConnectedSpace D := hw.simplyConnectedSpace
  obtain ⟨w,he⟩ := VK.lift_map hu.isEmbedding i (range_subset_iff.mpr fun x => x.property.1)
  have hw : IsEmbedding w := by
    apply IsEmbedding.of_comp w.continuous u.continuous
    exact (show u ∘ w = Subtype.val from congrArg DFunLike.coe he) ▸
      (IsEmbedding.subtypeVal (p := (· ∈ range u ∩ V)))
  have h : range w = u ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change u.comp w y ∈ V
      rw [he]
      exact y.property.2
    intro hx
    exact ⟨⟨u x,mem_range_self _,hx⟩,hu.injective (DFunLike.congr_fun he _)⟩
  let d := Classical.choice (inferInstance : Nonempty D)
  obtain ⟨g,hg⟩ := extend hu hv hc hw h (PathConnectedSpace.somePath (w d) a)
    (MonoidHom.id (FundamentalGroup A a)) (fun g => by rw [Subsingleton.elim g 1]; simp)
  exact fun x y hxy => show (MonoidHom.id _) x = (MonoidHom.id _) y by
    rw [hg,MonoidHom.comp_apply,MonoidHom.comp_apply,hxy]

theorem bijective [PathConnectedSpace A] (hu : IsOpenEmbedding u) (hv : IsOpen V)
    (hc : ∀ x, x ∈ range u ∨ x ∈ V) (hw : IsSimplyConnected (range u ∩ V))
    (hV : IsSimplyConnected V) (a : A) : Bijective (FundamentalGroup.map u a) :=
  ⟨injective hu hv hc hw a,surjective hu hv hc hw.isPathConnected hV a⟩

end TwoLink.External.PathCover
