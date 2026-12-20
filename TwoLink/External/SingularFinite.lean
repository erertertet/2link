module

public import TwoLink.External.SingularFiniteMV
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Finite generation for compact locally contractible spaces

For K compact in an open subset T of a locally contractible Hausdorff space,
an open neighborhood of K in T maps into T with finitely generated image on
integral homology. This uses compact induction at a fixed degree and
Mayer–Vietoris for nested pairs of open sets to reduce the overlap to a
smaller degree. No triangulation or finiteness of the overlap is presumed.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

open Set Filter
open scoped Topology
open Ambient (H)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {K L U V W T : Set X} {n : ℕ}

theorem empty_homology [IsEmpty X] (n : ℕ) : Subsingleton (H n X) := by
  have hz (x : H n X) : x = 0 := by
    obtain ⟨c,hc⟩ := represented x
    have h : c = 0 := Finsupp.ext fun σ => isEmptyElim (σ (center n))
    rw [h] at hc
    exact hc.unique Represents.zero
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem SmallImage.of_nullhomotopic (n : ℕ) {f : C(X,Y)} (hf : f.Nullhomotopic) :
    SmallImage (Ambient.push n f) := by
  obtain ⟨y,⟨h⟩⟩ := hf
  rw [Ambient.push_homotopy n h]
  let g := ContinuousMap.const Unit y
  have hg : SmallImage (Ambient.push n g) := by
    cases n with
    | zero =>
      apply SmallImage.cyclic _ (pt y)
      intro a
      obtain ⟨r,s,he⟩ := HZero.pair_span () () (fun _ => .inl rfl) a
      exact ⟨r+s,by rw [he,← add_zsmul,map_zsmul,push_pt]; rfl⟩
    | succ n =>
      let := contractible_homology n Unit
      exact SmallImage.of_subsingleton _
  apply SmallImage.of_factor hg
  intro a
  exact ⟨_,Ambient.push_comp n (.const X ()) g a⟩

variable [T2Space X]

/-- Shrink neighborhoods of K and L so that they overlap only inside W. -/
private lemma shrink (hk : IsCompact K) (hl : IsCompact L) (hu : IsOpen U)
    (hv : IsOpen V) (hku : K ⊆ U) (hlv : L ⊆ V) (hw : IsOpen W) (h : K ∩ L ⊆ W) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ K ⊆ A ∧ L ⊆ B ∧ A ⊆ U ∧ B ⊆ V ∧ A ∩ B ⊆ W := by
  have hd : Disjoint (K \ W) (L \ W) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (h ⟨hx.1,hy.1⟩)
  obtain ⟨S,R,hs,hr,hks,hlr,hdis⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hk.diff hw) (hl.diff hw) hd
  refine ⟨U ∩ (W ∪ S),V ∩ (W ∪ R),hu.inter (hw.union hs),hv.inter (hw.union hr),
    fun x hx => ⟨hku hx,or_iff_not_imp_left.mpr (fun h' => hks ⟨hx,h'⟩)⟩,
    fun x hx => ⟨hlv hx,or_iff_not_imp_left.mpr (fun h' => hlr ⟨hx,h'⟩)⟩,
    inter_subset_left,inter_subset_left,?_⟩
  intro x hx
  by_contra hn
  exact disjoint_left.mp hdis (hx.1.2.resolve_left hn) (hx.2.2.resolve_left hn)

private def Controlled (n : ℕ) (K T : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∃ h : U ⊆ T, InclFG n h

private theorem controlled_union
    (ih : ∀ k < n, ∀ {A B : Set X}, IsCompact A → IsOpen B → A ⊆ B → Controlled k A B)
    (hk : IsCompact K) (hl : IsCompact L) (ck : Controlled n K T) (cl : Controlled n L T) :
    Controlled n (K ∪ L) T := by
  obtain ⟨U,hu,hku,ut,p⟩ := ck
  obtain ⟨V,hv,hlv,vt,q⟩ := cl
  have hw : ∃ W : Set X, IsOpen W ∧ K ∩ L ⊆ W ∧ ∃ w : W ⊆ U ∩ V,
      ∀ k, k+1 = n → InclFG k w := by
    have h := inter_subset_inter hku hlv
    cases n with
    | zero => exact ⟨_,hu.inter hv,h,Subset.rfl,fun _ he => by cases he⟩
    | succ n =>
      obtain ⟨W,hw,hkw,w,r⟩ :=
        ih n (Nat.lt_succ_self n) (hk.inter_right hl.isClosed) (hu.inter hv) h
      exact ⟨W,hw,hkw,w,fun k he => (Nat.succ.inj he).symm ▸ r⟩
  obtain ⟨W,hw,hkw,w,r⟩ := hw
  obtain ⟨A,B,ha,hb,ka,lb,au,bv,ab⟩ := shrink hk hl hu hv hku hlv hw hkw
  exact ⟨_,ha.union hb,union_subset_union ka lb,_,
    InclFG.union ha hb hu hv au bv p q fun k he => (r k he).mono ab⟩

private theorem controlled (lc : LocallyContractibleSpace X) (n : ℕ)
    (hk : IsCompact K) (ht : IsOpen T) (hkt : K ⊆ T) : Controlled n K T := by
  induction n using Nat.strong_induction_on generalizing K T with
  | ind n ih =>
    let P (S : Set X) := ∃ L : Set X, S ⊆ L ∧ IsCompact L ∧ Controlled n L T
    suffices P K by
      obtain ⟨L,hkl,_,U,hu,hlu,h⟩ := this
      exact ⟨U,hu,hkl.trans hlu,h⟩
    apply hk.induction_on (p := P)
    · let := empty_homology (X := ↥(∅ : Set X)) n
      exact ⟨∅,Subset.rfl,isCompact_empty,∅,isOpen_empty,Subset.rfl,empty_subset _,
        SmallImage.of_subsingleton _⟩
    · rintro S R sr ⟨L,rl,h⟩
      exact ⟨L,sr.trans rl,h⟩
    · rintro S R ⟨A,sa,ha,ca⟩ ⟨B,rb,hb,cb⟩
      exact ⟨_,union_subset_union sa rb,ha.union hb,controlled_union ih ha hb ca cb⟩
    intro x hx
    obtain ⟨U,ut,hu,hn⟩ := lc x T (ht.mem_nhds (hkt hx))
    obtain ⟨V,vu,hv,hxv⟩ := mem_nhds_iff.mp hu
    obtain ⟨S,R,hs,hr,hsr,hxr,hd⟩ := (hk.diff hv).separation_of_notMem
      (show x ∉ K \ V from fun h => h.2 hxv)
    have hs' : K \ S ⊆ V := fun _ h => by_contra fun hn => h.2 (hsr ⟨h.1,hn⟩)
    refine ⟨K ∩ R,inter_mem_nhdsWithin K (hr.mem_nhds hxr),K \ S,
      fun _ h => ⟨h.1,disjoint_left.mp hd.symm h.2⟩,hk.diff hs,V,hv,hs',vu.trans ut,?_⟩
    exact InclFG.mono vu (SmallImage.of_nullhomotopic n hn)

/-- A compact subset of an open set has an open neighborhood whose integral
homology maps into that of the open set with finitely generated image. -/
theorem finite_neighborhood (lc : LocallyContractibleSpace X) (n : ℕ)
    (hk : IsCompact K) (ht : IsOpen T) (hkt : K ⊆ T) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∃ h : U ⊆ T, InclFG n h :=
  controlled lc n hk ht hkt

theorem finite_inclusion (lc : LocallyContractibleSpace X) (n : ℕ)
    (hk : IsCompact K) (ht : IsOpen T) (hkt : K ⊆ T) : InclFG n hkt := by
  obtain ⟨U,_,hku,_,hu⟩ := finite_neighborhood lc n hk ht hkt
  exact hu.mono hku

theorem finite_homology [CompactSpace X] (lc : LocallyContractibleSpace X) (n : ℕ) :
    Module.Finite ℤ (H n X) := by
  have hi := finite_inclusion lc n isCompact_univ isOpen_univ Subset.rfl
  let e := Homeomorph.Set.univ X
  suffices h : @Module.Finite ℤ (H n X) _ _ (AddCommGroup.toIntModule _) by
    convert h using 1
    exact Subsingleton.elim _ _
  apply SmallImage.surjective (SmallImage.postcomp hi (Ambient.push n e.toContinuousMap))
  intro x
  refine ⟨Ambient.push n e.symm.toContinuousMap x,?_⟩
  change Ambient.push n e.toContinuousMap (Ambient.push n (.id _) _) = _
  rw [Ambient.push_id,← Ambient.push_comp]
  exact Ambient.push_id n x

end TwoLink.Singular
