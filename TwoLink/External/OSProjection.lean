module

public import TwoLink.External.OSTower

/-!
# Restriction to a finite index normal subgroup

The finite crossed-product decomposition gives a projection to each
coset. Every such projection commutes with expansion in an ordered
abelian quotient, even when the two quotients do not factor through
one another. In particular the invariant rings are closed under all
these projections.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Function Crossed

variable {p : ℕ} {G B D : Type} [Group G] [Group B] [Finite B] [DivisionRing D]
  {r : Realization p G D} {U V : Subgroup G} {d : D}

def restrict (β : G →* B) (U : Subgroup G) := β.comp U.subtype

omit [Finite B] in
lemma kernel_restrict (β : G →* B) (U : Subgroup G) :
    kernel (restrict β U) = U ⊓ β.ker := by
  ext g
  constructor
  · intro h
    have hg := kernel_le _ h
    exact ⟨hg,(mem_kernel _ (⟨g,hg⟩ : U)).mp h⟩
  rintro ⟨hg,hb⟩
  exact (mem_kernel _ (⟨g,hg⟩ : U)).mpr hb

omit [Finite B] in
lemma Piece.up {β : G →* B} {b : B} (h : Piece r (restrict β U) b d) (hv : U ≤ V) :
    Piece r (restrict β V) b d := by
  rcases h with hz|⟨g,hg,h⟩
  · exact Or.inl hz
  exact Or.inr ⟨Subgroup.inclusion hv g,hg,div_mono r
    (by rw [kernel_restrict,kernel_restrict]; exact inf_le_inf hv le_rfl) h⟩

def decomposition (hl : r.Linnell) (β : G →* B) :
    D ≃+* crossed r (restrict β ⊤) :=
  (RingEquiv.ofBijective (Crossed.eval r (restrict β ⊤)) ⟨eval_injective hl,fun d =>
    finite_decomposition hl _ (by rw [hl.generated]; exact Subfield.mem_top d)⟩).symm

def cut (hl : r.Linnell) (β : G →* B) (b : B) : D →+ D :=
  AddMonoidHom.mk' (fun x => coeff (decomposition hl β x) b) (by
    intro x y
    rw [map_add]
    rfl)

lemma cut_eval (hl : r.Linnell) (β : G →* B) (b : B)
    (x : crossed r (restrict β ⊤)) : cut hl β b (Crossed.eval r _ x) = coeff x b := by
  change coeff (decomposition hl β ((decomposition hl β).symm x)) b = _
  rw [RingEquiv.apply_symm_apply]

lemma cut_piece (hl : r.Linnell) (β : G →* B) (b : B) {c : B}
    (h : Piece r (restrict β U) c d) :
    cut hl β b d = if b = c then d else 0 := by
  let z := h.up (V := ⊤) le_top
  have e := cut_eval hl β b (single c d z)
  rwa [eval_single,coeff_single] at e

lemma cut_at (hl : r.Linnell) (β : G →* B) (b : B) (x : crossed r (restrict β U)) :
    cut hl β b (Crossed.eval r _ x) = coeff x b := by
  rw [eval_sum,map_sum,Finset.sum_eq_single b]
  · rw [cut_piece hl β b (piece x b),ite_eq_left rfl]
  · intro c _ h
    rw [cut_piece hl β b (piece x c),ite_eq_right (Ne.symm h)]
  intro hb
  rw [Finsupp.notMem_support_iff.mp hb,map_zero]

lemma piece_cut (hl : r.Linnell) (β : G →* B) (b : B) (hd : d ∈ r.divClosure U) :
    Piece r (restrict β U) b (cut hl β b d) := by
  obtain ⟨x,rfl⟩ := finite_decomposition hl (restrict β U) hd
  rw [cut_at]
  exact piece _ _

lemma sum_cut [Fintype B] (hl : r.Linnell) (β : G →* B) (d : D) :
    ∑ b, cut hl β b d = d := by
  obtain ⟨x,rfl⟩ := finite_decomposition hl (restrict β ⊤) (d:=d)
    (by rw [hl.generated]; exact Subfield.mem_top _)
  simp only [cut_eval]
  rw [eval_sum]
  exact (Finsupp.sum_fintype (coeff x) (fun _ a => a) (fun _ => rfl)).symm

lemma cut_shift (hl : r.Linnell) (β : G →* B) (b : B) (d : D) (g : G) :
    cut hl β b (d * r.ρ g) = cut hl β (b * (β g)⁻¹) d * r.ρ g := by
  obtain ⟨x,rfl⟩ := finite_decomposition hl (restrict β ⊤) (d:=d)
    (by rw [hl.generated]; exact Subfield.mem_top _)
  rw [eval_sum,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hg : Piece r (restrict β ⊤) (β g) (r.ρ g) := Piece.atom r _ ⟨g,Subgroup.mem_top g⟩
  rw [cut_piece hl β b ((piece x c).mul hg),cut_piece hl β _ (piece x c),
    mul_inv_eq_iff_eq_mul,ite_mul,zero_mul]

variable {Q : Type} [CommGroup Q] [LinearOrder Q] [MulLeftMono Q] [MulRightMono Q]

omit [Finite B] in
lemma Piece.expansion (hl : r.Linnell) (π : U →* Q) (q : Q)
    {β : G →* B} {b : B} (h : Piece r (restrict β U) b d) :
    Piece r (restrict β U) b ((expand r π d).val q) := by
  rcases h with rfl|⟨g,hg,h⟩
  · rw [expand_zero hl]; exact Piece.zero _ _ _
  let i := kernel_le (restrict β U)
  have he : d = d * r.ρ (g : G)⁻¹ * r.ρ g := by
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  rw [he,expand_shift hl π (div_mono r i h) g,
    expand_restrict hl π (π.comp (Subgroup.inclusion i)) i (fun _ => rfl) h]
  rw [← hg]
  simpa only [one_mul] using
    (Piece.one_iff.mpr (expand_coeff hl (π.comp (Subgroup.inclusion i)) h (q*(π g)⁻¹)).inside).mul
      (Piece.atom r (restrict β U) g)

theorem expand_cut (hl : r.Linnell) (π : U →* Q) (β : G →* B) (b : B)
    (hd : d ∈ r.divClosure U) (q : Q) :
    (expand r π (cut hl β b d)).val q = cut hl β b ((expand r π d).val q) := by
  obtain ⟨x,rfl⟩ := finite_decomposition hl (restrict β U) hd
  rw [cut_at,eval_sum,expand_sum hl π _ _ (fun c _ => (piece x c).inside),sum_value,map_sum,
    Finset.sum_eq_single b]
  · rw [cut_piece hl β b ((piece x b).expansion hl π q),ite_eq_left rfl]
  · intro c _ h
    rw [cut_piece hl β b ((piece x c).expansion hl π q),ite_eq_right (Ne.symm h)]
  intro hb
  rw [Finsupp.notMem_support_iff.mp hb,expand_zero hl]
  exact map_zero _

def Closed (hl : r.Linnell) (β : G →* B) (S : Subring D) : Prop :=
  ∀ b : B, ∀ d ∈ S, cut hl β b d ∈ S

lemma ordinary_closed (hl : r.Linnell) (β : G →* B) (U : Subgroup G) :
    Closed hl β (finiteRing r U) := by
  intro b d hd
  obtain ⟨S,c,hS,rfl⟩ := diagonal hd
  rw [map_sum]
  refine Subring.sum_mem _ fun g hg => ?_
  have hp : Piece r (restrict β U) (β g) (r.k (c g) * r.ρ g) := by
    refine Or.inr ⟨⟨g,hS _ hg⟩,rfl,?_⟩
    change r.k (c g) * r.ρ g * r.ρ g⁻¹ ∈ _
    rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    exact scalar_mem _ _ _
  rw [cut_piece hl β b hp]
  split
  · exact Subring.mul_mem _ (finite_scalar _ _ _) (finite_rho _ (hS _ hg))
  exact Subring.zero_mem _

lemma Closed.step (hl : r.Linnell) (β : G →* B) (U : Subgroup G) [U.Normal]
    [V.Normal] {R : Invariant r V} (hc : Closed hl β R.ring) :
    Closed hl β (Invariant.step hl U R).ring := by
  intro b d hd
  have h : R.Good U d := hd
  refine ⟨(piece_cut hl β b h.1).inside,?_⟩
  intro Q _ _ _ _ π hk q
  change R.Tag π q _
  rw [expand_cut hl π β b h.1]
  have he : R.Tag π q ((expand r π d).val q) := h.2 Q π hk q
  rcases he with hz|⟨g,hg,hm⟩
  · exact Or.inl (by rw [hz,map_zero])
  refine Or.inr ⟨g,hg,?_⟩
  have t := hc (b * β (g : G)⁻¹) _ hm
  rwa [cut_shift,mul_inv_cancel_right] at t

attribute [local instance] Filtration.normal Ordered.Stage.group

theorem Filtration.closed {A : RFRS G} (F : Filtration A) (hl : r.Linnell)
    (β : G →* B) (i m : ℕ) : Closed hl β (F.level hl i m).ring := by
  induction m generalizing i with
  | zero => exact ordinary_closed hl β (F.K i)
  | succ m ih =>
    rw [Filtration.level]
    exact Closed.step hl β _ (ih _)


/-- Only elements in the division closure of the chosen finite index
subgroup need to be embedded in the two charts. Every coset coefficient
of an element of the global ring lies in this intersection after the
usual change of representative. -/
theorem Filtration.restricts_of {A : RFRS G} (F : Filtration A) (hl : r.Linnell)
    (M : ∀ n, Ordered.Stage r (A.H n))
    (h : ∀ n rev, ∀ a ∈ (F.level hl 0 n).ring, a ∈ r.divClosure (A.H n) →
      a ∈ ((M n).charts rev).L) : (F.tower hl).Restricts M := by
  intro n inst d hd rev
  let β := QuotientGroup.mk' (A.H n)
  let s := (M n).sectionH
  have hk : kernel (restrict β ⊤) = A.H n := by
    rw [kernel_restrict,inf_of_le_right le_top]
    exact QuotientGroup.ker_mk' _
  have mem (b : G ⧸ A.H n) : cut hl β b d * r.ρ (s.rep b)⁻¹ ∈ ((M n).charts rev).L := by
    apply h
    · exact Subring.mul_mem _ (F.closed hl β _ _ b d hd) ((F.level hl 0 n).atoms _
        (by rw [F.start]; exact Subgroup.mem_top _))
    apply div_mono r hk.le
    exact (Piece.iff_at (⟨s.rep b,Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) (s.right b)).mp
      (piece_cut hl β b (by rw [hl.generated]; exact Subfield.mem_top _))
  refine ⟨fun b => ⟨_,mem b⟩,?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (sum_cut hl β d)
  change cut hl β b d * r.ρ (s.rep b)⁻¹ * r.ρ (s.rep b) = _
  rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

end TwoLink.Algebra.Published.OS
