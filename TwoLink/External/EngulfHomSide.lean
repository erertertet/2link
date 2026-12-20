module

public import TwoLink.External.EngulfHomFill
public import TwoLink.External.RelativeSmooth

/-!
# A relative continuous homotopy of a plate into a cell

Cone the boundary to the center of the cell and fill the resulting prism.
Turn off time near the boundary, where the whole track is already in the
cell. Running the homotopy back after time one makes the change compactly
supported in space and time.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Sweep

open Set Topology Metric Function Filter
open scoped ContDiff Manifold

variable {p : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E 5) X]
  {A : Cell X} {f : E p → X}

def shell (A : Cell X) (f : E p → X) (q : E p × ℝ) : X :=
  if q.2 = 0 then f q.1 else if q.2 = 1 then A.map 0
  else A.map ((1 - q.2) • A.inv (f q.1))

lemma shell_side (hb : f '' frontier (box p) ⊆ range A.map)
    {x : E p} (hx : x ∈ frontier (box p)) (t : ℝ) :
    shell A f (x,t) = A.map ((1-t) • A.inv (f x)) := by
  by_cases h : t = 0
  · simp [shell,h,A.right (hb (mem_image_of_mem _ hx))]
  by_cases h' : t = 1
  · simp [shell,h']
  simp [shell,h,h']

lemma rim_eq (p : ℕ) : frontier (prism p) =
    (box p ×ˢ ({0} : Set ℝ) ∪ box p ×ˢ ({1} : Set ℝ)) ∪ frontier (box p) ×ˢ Icc 0 1 := by
  rw [prism,frontier_prod_eq,(box_compact p).isClosed.closure_eq,
    isClosed_Icc.closure_eq,frontier_Icc zero_le_one,← prod_union]
  rfl

lemma shell_continuous (hf : Continuous f) (hb : f '' frontier (box p) ⊆ range A.map) :
    ContinuousOn (shell A f) (frontier (prism p)) := by
  have hl : ContinuousOn (shell A f) (box p ×ˢ ({0} : Set ℝ)) := by
    apply (hf.comp continuous_fst).continuousOn.congr
    rintro ⟨x,t⟩ ⟨_,ht⟩
    simp [shell,show t = 0 from ht]
  have hu : ContinuousOn (shell A f) (box p ×ˢ ({1} : Set ℝ)) := by
    apply (continuousOn_const (c := A.map 0)).congr
    rintro ⟨x,t⟩ ⟨_,ht⟩
    simp [shell,show t = 1 from ht]
  rw [rim_eq]
  have hc := (box_compact p).isClosed
  apply (hl.union_of_isClosed hu (hc.prod isClosed_singleton)
    (hc.prod isClosed_singleton)).union_of_isClosed _
      ((hc.prod isClosed_singleton).union (hc.prod isClosed_singleton))
      (isClosed_frontier.prod isClosed_Icc)
  have hi : ContinuousOn (fun q : E p × ℝ => A.inv (f q.1)) (frontier (box p) ×ˢ Icc 0 1) :=
    A.inv_continuous.comp (hf.comp continuous_fst).continuousOn
      (fun _ h => hb (mem_image_of_mem _ h.1))
  exact (A.continuous.comp_continuousOn
    ((continuous_const.sub continuous_snd).continuousOn.smul hi)).congr
      (fun q h => shell_side hb h.1 q.2)

def tent (t : ℝ) := max 0 (1 - 2 * |t-1|)

lemma tent_cont : Continuous tent := by unfold tent; fun_prop

lemma tent_range (t : ℝ) : tent t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith [abs_nonneg (t-1)])⟩

lemma tent_off {t : ℝ} (ht : t ∉ Icc (1/2:ℝ) (3/2)) : tent t = 0 := by
  apply max_eq_left
  rw [mem_Icc] at ht
  have hh : t < 1/2 ∨ 3/2 < t := by grind
  rcases hh with h|h <;> linarith [le_abs_self (t-1),neg_le_abs (t-1)]

def active (p : ℕ) : Set (E p × ℝ) := interior (box p) ×ˢ Ioi 0

lemma active_open (p : ℕ) : IsOpen (active p) := isOpen_interior.prod isOpen_Ioi

variable [SimplyConnectedSpace X] [Subsingleton (Ambient.H₂ X)]

theorem continuous_move (hp : p = 1 ∨ p = 2) (hf : Continuous f)
    (hb : f '' frontier (box p) ⊆ range A.map) :
    ∃ (H : E p × ℝ → X) (D : Set (E p × ℝ)),
      Continuous H ∧ IsCompact D ∧ D ⊆ active p ∧ EqOn H (f ∘ Prod.fst) Dᶜ ∧
      ∀ x ∈ box p, H (x,1) ∈ range A.map := by
  classical
  obtain ⟨g,hg,he⟩ := prism_fill hp _ (shell_continuous hf hb)
  have he₀ (x : E p) (hx : x ∈ box p) : g (x,0) = f x := by
    have hx' : (x,0) ∈ frontier (prism p) := by rw [rim_eq]; exact Or.inl (Or.inl ⟨hx,rfl⟩)
    exact (he hx').trans (by simp [shell])
  have he₁ (x : E p) (hx : x ∈ box p) : g (x,1) = A.map 0 := by
    have hx' : (x,1) ∈ frontier (prism p) := by rw [rim_eq]; exact Or.inl (Or.inr ⟨hx,rfl⟩)
    exact (he hx').trans (by simp [shell])
  let L := Prod.fst '' (prism p ∩ g ⁻¹' (range A.map)ᶜ)
  have hl : IsCompact L :=
    ((prism_compact _).of_isClosed_subset (hg.preimage_isClosed_of_isClosed
      (prism_compact _).isClosed A.open_range.isClosed_compl) inter_subset_left).image continuous_fst
  have hi : L ⊆ interior (box p) := by
    rintro _ ⟨⟨x,t⟩,⟨⟨hx,ht⟩,hn⟩,rfl⟩
    by_contra hu
    have hb' : x ∈ frontier (box p) := ⟨subset_closure hx,hu⟩
    have hs : (x,t) ∈ frontier (prism p) := by rw [rim_eq]; exact Or.inr ⟨hb',ht⟩
    exact hn ⟨_,((he hs).trans (shell_side hb hb' t)).symm⟩
  obtain ⟨C,b,hC,hsub,hs,hb₁,hb₀,hr⟩ := RelativeSmooth.cutoff hl isOpen_interior hi
  let τ (x : E p) (t : ℝ) := b x * tent t
  have hτ (x : E p) (t : ℝ) : τ x t ∈ Icc 0 1 :=
    ⟨mul_nonneg (hr _).1 (tent_range _).1,
      (mul_le_of_le_one_right (hr _).1 (tent_range _).2).trans (hr _).2⟩
  let H (q : E p × ℝ) := if q.1 ∈ box p then g (q.1,τ q.1 q.2) else f q.1
  let D := C ×ˢ Icc (1/2:ℝ) (3/2)
  have hfix : EqOn H (f ∘ Prod.fst) Dᶜ := by
    rintro ⟨x,t⟩ h
    change (x,t) ∉ D at h
    by_cases hx : x ∈ box p
    · have hz : τ x t = 0 := by
        by_cases hu : x ∈ C
        · rw [show τ x t = b x * tent t from rfl,
            tent_off (fun ht => h ⟨hu,ht⟩),mul_zero]
        · simp [τ,hb₀ _ hu]
      simp [H,hx,hz,he₀ _ hx]
    simp [H,hx]
  refine ⟨H,D,?_,hC.prod isCompact_Icc,fun _ h => ⟨hsub h.1,
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h.2.1⟩,hfix,?_⟩
  · let S : Set (E p × ℝ) := Prod.fst ⁻¹' box p
    have h₁ : ContinuousOn H S := by
      have hm : Continuous (fun q : E p × ℝ => (q.1,τ q.1 q.2)) :=
        continuous_fst.prodMk ((hs.continuous.comp continuous_fst).mul
          (tent_cont.comp continuous_snd))
      exact (hg.comp hm.continuousOn (fun q h => ⟨h,hτ _ _⟩)).congr
        (fun q h => ite_eq_left h)
    let T : Set (E p × ℝ) := Prod.fst ⁻¹' (interior (box p))ᶜ
    have h₂ : ContinuousOn H T := (hf.comp continuous_fst).continuousOn.congr
      (fun q h => hfix (fun hh => h (hsub hh.1)))
    have hu : S ∪ T = univ := eq_univ_of_forall fun q =>
      or_iff_not_imp_right.mpr (fun h =>
        show q.1 ∈ box p from interior_subset (not_not.mp (show ¬q.1 ∉ interior (box p) from h)))
    have hu' := h₁.union_of_isClosed h₂ ((box_compact _).isClosed.preimage continuous_fst)
      (isOpen_interior.isClosed_compl.preimage continuous_fst)
    rwa [hu,continuousOn_univ] at hu'
  intro x hx
  simp only [H,ite_eq_left hx]
  by_cases h : x ∈ L
  · have hb' : b x = 1 := interior_subset (hb₁ h)
    simp [τ,hb',tent,he₁ x hx]
  by_contra hn
  exact h ⟨(x,τ x 1),⟨⟨hx,hτ x 1⟩,hn⟩,rfl⟩

end TwoLink.External.Engulf.Sweep
