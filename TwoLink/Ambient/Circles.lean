module

public import TwoLink.Ambient.Caps
public import TwoLink.Ambient.Middle

/-!
# Surgery on circles and recovery of the old end

A piece records the fundamental group and the boundary maps of a
representative of the marked bordism class. The allowed representatives
are a parameter. Only single connected sums and single circle surgeries
are required. Finite generation and finite normal generation are handled
in the proof.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Ambient.Bordism

open TwoLink.Algebra

variable {G P : Type} [Group G] [Group P] {φ : G →* P}

structure Piece (φ : G →* P) where
  W : Type
  [top : TopologicalSpace W]
  point : W
  fg : Group.FG (FundamentalGroup W point)
  source : G →* FundamentalGroup W point
  dest : FundamentalGroup W point →* P
  triangle : dest.comp source = φ

attribute [instance] Piece.top

abbrev Piece.π (b : Piece φ) := FundamentalGroup b.W b.point

/-- The two local operations, relative to the boundary, on representatives.
The second operation need only kill the indicated element and remain a
quotient over P. The kernel equality follows for the final composite. -/
structure CircleMoves (ok : Piece φ → Prop) : Prop where
  add : ∀ b, ok b → ∀ y : P, ∃ c, ok c ∧ b.dest.range ≤ c.dest.range ∧ y ∈ c.dest.range
  kill : ∀ b, ok b → ∀ z ∈ b.dest.ker, ∃ c, ok c ∧
    ∃ q : b.π →* c.π, Function.Surjective q ∧ c.dest.comp q = b.dest ∧ q z = 1

namespace CircleMoves

variable {ok : Piece φ → Prop} (M : CircleMoves ok)

include M in
theorem add_all {s : Set P} (hs : s.Finite) (b : Piece φ) (hb : ok b) :
    ∃ c, ok c ∧ s ⊆ c.dest.range := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨b,hb,Set.empty_subset _⟩
  | @insert y t _ _ ih =>
    obtain ⟨c,hc,ht⟩ := ih
    obtain ⟨d,hd,hcd,hy⟩ := M.add c hc y
    refine ⟨d,hd,?_⟩
    rintro z (rfl|hz)
    · exact hy
    · exact hcd (ht hz)

include M in
theorem onto [Group.FG P] (b : Piece φ) (hb : ok b) :
    ∃ c, ok c ∧ Function.Surjective c.dest := by
  obtain ⟨s,hg,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG P)
  obtain ⟨c,hc,hr⟩ := M.add_all hs b hb
  have he : ⊤ ≤ c.dest.range := hg ▸ (Subgroup.closure_le _).mpr hr
  exact ⟨c,hc,fun y => MonoidHom.mem_range.mp (he (show y ∈ ⊤ from trivial))⟩

include M in
theorem kill_all (b : Piece φ) (hb : ok b) {s : Set b.π} (hs : s.Finite)
    (hker : s ⊆ b.dest.ker) :
    ∃ c, ok c ∧ ∃ q : b.π →* c.π, Function.Surjective q ∧ c.dest.comp q = b.dest ∧
      s ⊆ q.ker := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨b,hb,MonoidHom.id _,Function.surjective_id,rfl,Set.empty_subset _⟩
  | @insert z t _ _ ih =>
    obtain ⟨c,hc,q,hq,he,ht⟩ := ih (fun a ha => hker (Set.mem_insert_of_mem _ ha))
    have hz : q z ∈ c.dest.ker := by
      rw [MonoidHom.mem_ker,← MonoidHom.comp_apply,he]
      exact hker (Set.mem_insert _ _)
    obtain ⟨d,hd,r,hr,hrc,hrz⟩ := M.kill c hc _ hz
    refine ⟨d,hd,r.comp q,hr.comp hq,by rw [← MonoidHom.comp_assoc,hrc,he],?_⟩
    rintro y (rfl|hy)
    · exact hrz
    · change r (q y) = 1
      rw [show q y = 1 from ht hy,map_one]

include M in
theorem adjust (hfp : Group.IsFinitelyPresented P) (b : Piece φ) (hb : ok b) :
    ∃ c, ok c ∧ Function.Bijective c.dest := by
  obtain ⟨_,p,hp,_⟩ := hfp.out
  have : Group.FG P := Group.fg_of_surjective hp
  obtain ⟨c,hc,hsc⟩ := M.onto b hb
  let _ := c.fg
  obtain ⟨s,hs,he⟩ := finite_normal_kernel c.dest hsc
  have hk : s ⊆ c.dest.ker := by rw [← he]; exact Subgroup.subset_normalClosure
  obtain ⟨d,hd,q,hq,hqd,hkq⟩ := M.kill_all c hc hs hk
  have hle : c.dest.ker ≤ q.ker := by rw [← he]; exact Subgroup.normalClosure_le_normal hkq
  refine ⟨d,hd,(MonoidHom.ker_eq_bot_iff _).mp (le_bot_iff.mp ?_),?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := hq y
    exact hle (show x ∈ c.dest.ker by rw [← hqd]; exact hy)
  · intro y
    obtain ⟨z,rfl⟩ := hsc y
    exact ⟨q z,DFunLike.congr_fun hqd z⟩

end CircleMoves

/-- Normal generation is pulled back through the corrected isomorphism.
This is the algebraic van Kampen test when the original trace is glued in. -/
theorem Piece.normal {m : ℕ} {μ : Fin m → G} (b : Piece φ) (h : Function.Bijective b.dest)
    (t : Target μ φ) : Subgroup.normalClosure (Set.range b.source) = ⊤ := by
  have e : b.dest ∘ (b.source ∘ μ) = φ ∘ μ :=
    funext fun i => DFunLike.congr_fun b.triangle (μ i)
  have hf := normal_generators_map (f := (MulEquiv.ofBijective b.dest h).symm.toMonoidHom)
    t.normal (MulEquiv.ofBijective b.dest h).symm.surjective
  rw [← e] at hf
  let p := MulEquiv.ofBijective b.dest h
  have he : p.symm.toMonoidHom ∘ (b.dest ∘ (b.source ∘ μ)) = b.source ∘ μ :=
    funext fun i => p.symm_apply_apply _
  change Subgroup.normalClosure (Set.range (p.symm.toMonoidHom ∘ _)) = ⊤ at hf
  rw [he] at hf
  apply top_unique
  rw [← hf]
  apply Subgroup.normalClosure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨μ i,rfl⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 4) X] {m : ℕ}
    {L : Link X m} {x : L.Exterior} {μ : Fin m → L.GroupAt x}

/-- Geometry of the 3-handle trace, its spin bordism class, and gluing
back the trace to an admissible representative. The gluing rule only
requires normal generation of the image of the old end. -/
structure Construction (μ : Fin m → L.GroupAt x) (φ : L.GroupAt x →* P) where
  splitting : Splitting (φ ∘ μ)
  trace : Trace L splitting
  admissible : Piece φ → Prop
  represent : ∀ a, trace.difference a = 0 → ∃ b, admissible b
  circles : CircleMoves admissible
  glue : ∀ b, admissible b → Subgroup.normalClosure (Set.range b.source) = ⊤ →
    ∃ v : Candidate L, ∃ e : v.At x ≃* b.π,
      e.toMonoidHom.comp (FundamentalGroup.map v.F.bottom x) = b.source

theorem Construction.initial {f : L.GroupAt x →* P} (c : Construction μ f) (t : Target μ f) :
    Nonempty (MarkedState f) := by
  obtain ⟨a,ha⟩ := c.trace.cancel t.basis t.toTargetGroup
  obtain ⟨b,hb⟩ := c.represent a ha
  obtain ⟨w,hw,hiso⟩ := c.circles.adjust t.fp b hb
  obtain ⟨v,e,he⟩ := c.glue w hw (w.normal hiso t)
  refine ⟨⟨v,⟨e.trans (MulEquiv.ofBijective w.dest hiso),?_⟩⟩⟩
  change (w.dest.comp e.toMonoidHom).comp _ = _
  rw [MonoidHom.comp_assoc,he,w.triangle]

end TwoLink.Ambient.Bordism
