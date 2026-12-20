module

public import TwoLink.External.MilnorRep

/-!
# The singular projective resolution

The total space is contractible. Its augmented singular complex is
therefore exact, and the action on lifts makes this a projective
resolution of the trivial integral representation.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open CategoryTheory Singular
open CategoryTheory.Limits

variable (P : Type) [Group P]

def diff (n : ℕ) : chains P (n+1) ⟶ chains P n :=
  Rep.ofHom ⟨linear (d n),fun g => LinearMap.ext fun c => d_push (act g) c⟩

def aug : Chain 0 (Total P) →+ ℤ := lift fun _ => 1

omit [Group P] in
@[simp] lemma aug_single (σ : Simplex 0 (Total P)) : aug P (single σ) = 1 :=
  lift_single _ _

def ε : chains P 0 ⟶ Rep.trivial ℤ P ℤ :=
  Rep.ofHom ⟨linear (aug P),by
    intro g
    have h : (aug P).comp (push 0 (act g)) = aug P := by
      apply chain_ext
      intro σ
      rw [AddMonoidHom.comp_apply,push_single,aug_single,aug_single]
    exact LinearMap.ext fun x => DFunLike.congr_fun h x⟩

theorem aug_formula (c : Chain 0 (Total P)) : classZero c = aug P c • pt (vertex P) := by
  have hs (σ : Simplex 0 (Total P)) : classZero (single σ) = pt (vertex P) := by
    have he : σ = ContinuousMap.const _ (σ HZero.base) :=
      ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim _ _)
    exact (congrArg (fun τ => classZero (single τ)) he).trans (pt_eq _ _)
  let u : ℤ →+ Ambient.H 0 (Total P) :=
    AddMonoidHom.mk' (fun z : ℤ => z • pt (vertex P)) (fun a b => add_zsmul _ _ _)
  have h : classZero = u.comp (aug P) := by
    apply chain_ext
    intro σ
    rw [hs,AddMonoidHom.comp_apply,aug_single]
    exact (one_zsmul _).symm
  exact DFunLike.congr_fun h c

lemma square (n : ℕ) : diff P (n+1) ≫ diff P n = 0 :=
  hom_ext fun σ => d_d (single σ)

lemma diff_ε : diff P 0 ≫ ε P = 0 := by
  apply hom_ext
  intro σ
  change aug P (d 0 (single σ)) = 0
  rw [d_edge,map_sub,aug_single,aug_single,sub_self]

def complex : ChainComplex (Rep ℤ P) ℕ :=
  ChainComplex.of (chains P) (diff P) (square P)

lemma boundary (n : ℕ) : (complex P).d (n+1) n = diff P n := ChainComplex.of_d _ _ _

lemma exact_diff (n : ℕ) : (ShortComplex.mk _ _ (square P n)).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep ℤ P) (ModuleCat ℤ)),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  let z : Cycles n (Total P) := ⟨c,hc⟩
  exact (class_zero_iff z).mp ((contractible_homology n (Total P)).elim _ _)

lemma exact_aug : (ShortComplex.mk _ _ (diff_ε P)).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep ℤ P) (ModuleCat ℤ)),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change aug P c = 0 at hc
  exact (represents_zero_dim (X := Total P) c).zero_iff.mp (by rw [aug_formula,hc,zero_smul])

lemma epi_aug : Epi (ε P) := by
  apply (Rep.epi_iff_surjective _).mpr
  intro r
  let σ : Simplex 0 (Total P) := ContinuousMap.const _ (vertex P)
  refine ⟨(r : ℤ) • single σ,?_⟩
  change aug P ((r : ℤ) • single σ) = (r : ℤ)
  rw [map_zsmul,aug_single,zsmul_eq_mul,Int.cast_id,mul_one]

lemma exact_next (n : ℕ) : (complex P).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+1+1) (n+1) n (by simp) (by simp)]
  simp only [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',boundary]
  exact exact_diff P n

set_option backward.isDefEq.respectTransparency false in
def resolution : ProjectiveResolution (Rep.trivial ℤ P ℤ) where
  complex := complex P
  projective := projective P
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ε P,by rw [boundary]; exact diff_ε P⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨exact_aug P,epi_aug P⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp; exact (boundary P 0).symm) (by simp)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply exact_next
      · apply ChainComplex.exactAt_succ_single_obj⟩

end TwoLink.External.Milnor
