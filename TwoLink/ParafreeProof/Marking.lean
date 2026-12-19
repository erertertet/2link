module

public import TwoLink.ParafreeProof.FiniteNil
public import TwoLink.Ambient.NilTest

/-!
# Passing from abstract parafreeness to a marked comparison

The only finite generation used to mark the stages is that of the free
source. For separation, first find any finite prime-power quotient of
a lower-central stage. Lift it to a compatible integral unitriangular
action using the marked comparison, then reduce at the requested prime.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

open TwoLink.Ambient

variable {m : ℕ} {P G Q : Type} [Group G] [Group P] [Group Q] {μ : Fin m → G}

theorem Parafree.mark (h : Parafree m P) : ∃ x : Fin m → P, AbelianBasis x := by
  obtain ⟨e⟩ := h.abelianization
  choose x hx using fun i : Fin m =>
    Group.Abelianization.surjective_of P (e (Group.Abelianization.of (FreeGroup.of i)))
  have he : Group.Abelianization.map (FreeGroup.lift x) = e.toMonoidHom := by
    have eq : (Group.Abelianization.map (FreeGroup.lift x)).comp Group.Abelianization.of =
        e.toMonoidHom.comp Group.Abelianization.of := by
      apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply,Group.Abelianization.map_of,FreeGroup.lift_apply_of]
      exact hx i
    apply MonoidHom.ext
    intro a
    obtain ⟨w,rfl⟩ := Group.Abelianization.surjective_of _ a
    exact DFunLike.congr_fun eq w
  exact ⟨x,by rw [AbelianBasis,he]; exact e.bijective⟩

theorem Parafree.test (h : Parafree m G) (hab : AbelianBasis μ) : NilTest μ := by
  intro n
  have sur := stage_surjective hab n
  refine ⟨?_,sur⟩
  obtain ⟨e⟩ := h.2 n
  have := nilQuot_nilpotent (FreeGroup (Fin m)) n
  have inj := NilFinite.hopfian (f := e.symm.toMonoidHom.comp (stage μ n))
    (e.symm.surjective.comp sur)
  exact fun _ _ he => inj (congrArg e.symm he)

theorem nil_compare (h : NilTest μ) (Q : Type) [Group Q] [Group.IsNilpotent Q] :
    Function.Bijective (fun f : G →* Q => f.comp (FreeGroup.lift μ)) := by
  constructor
  · intro f g eq
    apply nil_ext h.basis
    intro i
    simpa only [MonoidHom.comp_apply,FreeGroup.lift_apply_of] using
      DFunLike.congr_fun eq (FreeGroup.of i)
  · intro u
    obtain ⟨n,hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
      (inferInstance : Group.IsNilpotent Q)
    let e := MulEquiv.ofBijective _ (h n)
    let q := QuotientGroup.mk' (series G n)
    let a := QuotientGroup.mk' (series (FreeGroup (Fin m)) n)
    let f := (factorAt u hn).comp (e.symm.toMonoidHom.comp q)
    refine ⟨f,MonoidHom.ext fun w => ?_⟩
    change factorAt u hn (e.symm (e (a w))) = _
    rw [e.symm_apply_apply]
    exact factorAt_apply u hn w

theorem p_compare {p : ℕ} [Fact p.Prime] (h : NilTest μ) :
    PComparison p (FreeGroup.lift μ) := by
  intro Q _ _ hQ
  have := hQ.isNilpotent
  exact nil_compare h _

theorem Parafree.some_prime (h : Parafree m P) {g : P} (hg : g ≠ 1) :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Type) (_ : Group Q) (_ : Finite Q),
      IsPGroup p Q ∧ ∃ f : P →* Q, f g ≠ 1 := by
  have ex : ∃ n, g ∉ series P n := by
    by_contra! he
    have mem : g ∈ residual P := Subgroup.mem_iInf.mpr he
    rw [h.1] at mem
    exact hg mem
  obtain ⟨n,hn⟩ := ex
  let q := QuotientGroup.mk' (series P n)
  have hq : q g ≠ 1 := fun e => hn ((QuotientGroup.eq_one_iff _).mp e)
  obtain ⟨e⟩ := h.2 n
  have := nilQuot_nilpotent P n
  have : Group.FG (NilQuot P n) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨p,hp,T,_,_,ht,f,hf⟩ := NilFinite.detect hq
  exact ⟨p,hp,T,inferInstance,inferInstance,ht,f.comp q,hf⟩

open Triangular

theorem change_prime (h : NilTest μ) {r : ℕ} [Fact r.Prime] [Finite Q]
    (hq : IsPGroup r Q) (f : G →* Q) {g : G} (hg : f g ≠ 1)
    (p : ℕ) [Fact p.Prime] :
    ∃ (T : Type) (_ : Group T) (_ : Finite T), IsPGroup p T ∧ ∃ t : G →* T, t g ≠ 1 := by
  classical
  let K := ModChar r
  have : Group.IsNilpotent Q := hq.isNilpotent
  have : Group.IsNilpotent (K ≀ᵣ Q) := (pgroup_wreath (pgroup_modChar r) hq).isNilpotent
  let _ := Fintype.ofFinite (Q → K)
  let M := Regular.compatible K Q
  let π : M →* Q := Regular.permutation
  choose s hs using (show Function.Surjective π from Regular.permutation_surjective)
  obtain ⟨l,hl⟩ := (nil_compare h M).2 (FreeGroup.lift (fun i => s (f (μ i))))
  have he : π.comp l = f := by
    apply (nil_compare h Q).1
    apply FreeGroup.ext_hom
    intro i
    dsimp only
    rw [MonoidHom.comp_assoc,show l.comp (FreeGroup.lift μ) = _ from hl]
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hs]
  have ha : Regular.matrices (l g) ≠ 1 := by
    intro hc
    apply hg
    rw [← he]
    exact Regular.kernel_le (show l g ∈ Regular.matrices.ker from hc)
  obtain ⟨T,_,_,ht,a,ha⟩ := Triangular.residuallyP _ p _ ha
  exact ⟨T,inferInstance,inferInstance,ht,a.comp (Regular.matrices.comp l),ha⟩

theorem Parafree.residually_p (h : Parafree m P) (p : ℕ) [Fact p.Prime] : ResiduallyP p P := by
  intro g hg
  obtain ⟨x,hx⟩ := h.mark
  obtain ⟨r,hr,Q,_,_,hq,f,hf⟩ := h.some_prime hg
  have : Fact r.Prime := ⟨hr⟩
  exact change_prime (h.test hx) hq f hf p

end TwoLink.Algebra
