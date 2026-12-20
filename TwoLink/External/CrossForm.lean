module

public import TwoLink.External.CrossDisk
public import TwoLink.External.CrossPrism

/-!
# A chain-level intersection pairing

The alternating diagonal cocycle pairs a two-chain with a three-chain.
It vanishes for disjoint supports. Its boundary identity follows by
applying it to the boundary of the product of two three-chains.
Moving normal coordinates inside a tube shows that the pairing of the
core with a transverse disk is nonzero.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cross

open Set Topology Cut Local Product External.Diag
open scoped unitInterval

structure Form (X : Type) [TopologicalSpace X] where
  f : Weight 5 (X × X)
  thom : IsThom f
  swap : ∀ z, f (push 5 .prodSwap z) = -f z

namespace Form

variable {X : Type} [TopologicalSpace X]

theorem exists_form [T2Space X] [ChartedSpace Model X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] : Nonempty (Form X) := by
  obtain ⟨f,hf,he⟩ := alternating_thom (X := X)
  exact ⟨f,hf,he⟩

variable (B : Form X)

def pair (a : Chain 2 X) (b : Chain 3 X) := B.f (s23.mul a b)

lemma add_left (a b : Chain 2 X) (c : Chain 3 X) :
    B.pair (a+b) c = B.pair a c + B.pair b c := by
  rw [pair,Op.add_left,map_add]; rfl

lemma sub_left (a b : Chain 2 X) (c : Chain 3 X) :
    B.pair (a-b) c = B.pair a c - B.pair b c := by
  rw [pair,Op.sub_left,map_sub]; rfl

lemma add_right (a : Chain 2 X) (b c : Chain 3 X) :
    B.pair a (b+c) = B.pair a b + B.pair a c := by
  rw [pair,map_add,map_add]; rfl

lemma smul_left (n : ℤ) (a : Chain 2 X) (b : Chain 3 X) :
    B.pair (n • a) b = n • B.pair a b := by
  rw [pair,Op.smul_left,map_zsmul]; rfl

lemma smul_right (n : ℤ) (a : Chain 2 X) (b : Chain 3 X) :
    B.pair a (n • b) = n • B.pair a b := by
  rw [pair,map_zsmul,map_zsmul]; rfl

lemma disjoint {a : Chain 2 X} {b : Chain 3 X} {U V : Set X}
    (ha : Inside U a) (hb : Inside V b) (h : Disjoint U V) : B.pair a b = 0 := by
  apply B.thom.away
  apply (s23.inside ha hb).mono
  rintro ⟨x,y⟩ ⟨hx,hy⟩ (e : x = y)
  exact Set.disjoint_left.mp h hx (e.symm ▸ hy)

lemma boundary (a b : Chain 3 X) :
    B.pair (d 2 a) b + B.pair (d 2 b) a = 0 := by
  have he := B.thom.boundary (s33.mul a b)
  rw [d_s33,← swap_s23,map_sub,B.swap,sub_neg_eq_add] at he
  exact he

def move (t : C(S × Cut.E,X)) (a : S) : C(I × TubeSpace, X × X) :=
  ⟨fun p => (t (a,(1 - p.1.val) • p.2.2),t (p.2.1,(-p.1.val) • p.2.2)),by fun_prop⟩

lemma move_away {t : C(S × Cut.E,X)} (ht : Function.Injective t) (a : S)
    (r : I) (y : TubeSpace) (hy : y ∉ ({(a,0)} : Set TubeSpace)) :
    move t a (r,y) ∈ off X := by
  intro h
  have he : (a,(1 - r.val) • y.2) = (y.1,(-r.val) • y.2) := ht h
  have hu : (1 - r.val) • y.2 = (-r.val) • y.2 := congrArg Prod.snd he
  rw [sub_smul,one_smul,neg_smul,sub_eq_add_neg,add_eq_right] at hu
  have hv : y.1 = a := congrArg Prod.fst he.symm
  exact hy (Prod.ext hv hu)

def reverse (t : C(S × Cut.E,X)) : C(TubeSpace,X) :=
  t.comp ((ContinuousMap.id S).prodMap (Homeomorph.neg Cut.E).toContinuousMap)

lemma vertical_nonzero [T2Space X] [ChartedSpace Model X]
    {g : C(TubeSpace,X)} (hg : IsOpenEmbedding g) (p : TubeSpace)
    {z : Chain 5 TubeSpace} (hz : z ∈ Cyc 5 {p}) (hne : z ∉ Bdy 5 {p}) :
    B.f (push 5 ((vertical (g p)).comp g) z) ≠ 0 := by
  have e : g ⁻¹' {g p} = {p} := Set.ext fun _ => hg.injective.eq_iff
  have hv := cyc_push g (K := {g p}) (a := z) (by rw [e]; exact hz)
  rw [push_comp,Ne,vertical_zero_iff B.thom _ hv]
  intro h
  have he := excision_inj hg isClosed_singleton (singleton_subset_iff.mpr (mem_range_self p)) h
  exact hne (e ▸ he)

theorem core_disk [T2Space X] [ChartedSpace Model X]
    {t : C(S × Cut.E,X)} (ht : IsOpenEmbedding t)
    {x : Ambient.H 2 S} {z : Chain 2 S} (hz : Represents z x) (hx : x ≠ 0)
    {D : Chain 3 Cut.E} (hD : d 2 D = push 2 unitSphere z) (a : S) :
    B.pair (push 2 (core t) z) (push 3 (t.comp (vertical a)) D) ≠ 0 := by
  have he : IsOpenEmbedding (reverse t) :=
    ht.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg Cut.E).isOpenEmbedding)
  have hcyc : s23.mul z D ∈ Cyc 5 {(a,0)} :=
    cyc_mono (singleton_subset_iff.mpr (show (a,(0:Cut.E)) ∈ central from ⟨a,rfl⟩))
      (disk_cycle hz.cycle hD)
  have start : (move t a).comp (vertical (0 : I)) =
      ContinuousMap.prodSwap.comp ((core t).prodMap (t.comp (vertical a))) := by
    apply ContinuousMap.ext
    intro y
    change (t (a,(1 - (0:ℝ)) • y.2),t (y.1,(-(0:ℝ)) • y.2)) =
      (t (a,y.2),t (y.1,0))
    simp
  have finish : (move t a).comp (vertical (1 : I)) =
      (vertical (reverse t (a,0))).comp (reverse t) := by
    apply ContinuousMap.ext
    intro y
    change (t (a,(1 - (1:ℝ)) • y.2),t (y.1,(-(1:ℝ)) • y.2)) =
      (t (a,-(0:Cut.E)),t (y.1,-y.2))
    simp
  have e := slide B.thom (move t a) hcyc (move_away ht.injective a)
  rw [start,finish,push_comp,B.swap,← Op.natural] at e
  intro h
  apply B.vertical_nonzero he (a,0) hcyc (disk_nonzero hz hx hD a)
  exact e.symm.trans ((congrArg Neg.neg h).trans neg_zero)

end Form
end TwoLink.Singular.Cross
