module

public import TwoLink.External.OSCharacters
public import TwoLink.External.OSProduct

/-!
# Lexicographic flags in both orientations

A direction retains its target group and a finite flag of characters.
Switching the orientation changes only the linear order on that same
group. Concatenating flags orders the corresponding product
lexicographically in either orientation.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OS

open scoped Classical
open Gradient Ordered Function

variable {G Q P : Type} [Group G] [CommGroup Q] [CommGroup P]
  {H : Subgroup G} {rev : Bool} {L : List (Character Q)} {M : List (Character P)}

lemma falls_comp_append (f : G →* Q) (L : List (Character Q)) (N : List (Character G)) (x : G) :
    Falls (L.map (fun c => c.comp f) ++ N) x ↔
      Falls L (f x) ∨ ((∀ c ∈ L, ht c (f x) = 0) ∧ Falls N x) := by
  induction L with
  | nil => simp [Falls]
  | cons c L ih =>
    simp only [List.map_cons,List.cons_append,Falls,ih,List.mem_cons,forall_eq_or_imp]
    change ht c (f x) < 0 ∨ ht c (f x) = 0 ∧ _ ↔ _
    tauto

lemma falls_comp (f : G →* Q) (L : List (Character Q)) (x : G) :
    Falls (L.map (fun c => c.comp f)) x ↔ Falls L (f x) := by
  simpa [Falls] using falls_comp_append f L [] x

lemma not_falls {L : List (Character Q)} (x : Q) (h : ∀ c ∈ L, ht c x = 0) :
    ¬ Falls L x := by
  induction L with
  | nil => exact id
  | cons c L ih =>
    rw [Falls,h c (List.mem_cons_self ..)]
    exact fun e => e.elim (lt_irrefl _) (fun k => ih (fun f hf => h _ (List.mem_cons_of_mem _ hf)) k.2)

/-- A comparison relation carried by a flag, with the corresponding
ordered group instances. -/
structure FlagOrder (L : List (Character Q)) (rev : Bool) where
  order : LinearOrder Q
  left : letI := order; MulLeftMono Q
  right : letI := order; MulRightMono Q
  cmp : letI := order; ∀ u v : Q, Before L rev u v ↔ u < v

lemma FlagOrder.separates (o : FlagOrder L false) : Separates L := by
  let ord := o.order
  let ml := o.left
  intro u v ne
  rcases lt_or_gt_of_ne ne with h|h
  · right
    have e := (o.cmp 1 (v*u⁻¹)).mpr
      (by simpa using mul_lt_mul_right h u⁻¹ |>.trans_eq (mul_comm _ _))
    simpa [Before,orient] using e
  left
  have e := (o.cmp 1 (u*v⁻¹)).mpr
    (by simpa using mul_lt_mul_right h v⁻¹ |>.trans_eq (mul_comm _ _))
  simpa [Before,orient] using e

lemma all_zero (s : Separates L) (q : Q) : (∀ c ∈ L, ht c q = 0) ↔ q = 1 := by
  refine ⟨fun h => ?_,fun e c _ => by rw [e,ht_one]⟩
  by_contra ne
  have hh := s q 1 ne
  rw [inv_one,mul_one,one_mul] at hh
  exact hh.elim (not_falls q h) (not_falls _ (fun c hc => by rw [ht_inv,h c hc,neg_zero]))

def fst (Q P : Type) [CommGroup Q] [CommGroup P] : Q ×ₗ P →* Q where
  toFun x := (ofLex x).1
  map_one' := rfl
  map_mul' _ _ := rfl

def snd (Q P : Type) [CommGroup Q] [CommGroup P] : Q ×ₗ P →* P where
  toFun x := (ofLex x).2
  map_one' := rfl
  map_mul' _ _ := rfl

def joined (L : List (Character Q)) (M : List (Character P)) : List (Character (Q ×ₗ P)) :=
  L.map (fun c => c.comp (fst Q P)) ++ M.map (fun c => c.comp (snd Q P))

lemma before_joined (s : Separates L) (rev : Bool) (x y : Q ×ₗ P) :
    Before (joined L M) rev x y ↔
      Before L rev (ofLex x).1 (ofLex y).1 ∨
      (ofLex x).1 = (ofLex y).1 ∧ Before M rev (ofLex x).2 (ofLex y).2 := by
  unfold Before joined
  rw [falls_comp_append,falls_comp,all_zero s]
  cases rev
  · simp only [orient,Bool.false_eq_true,↓reduceIte,map_mul,map_inv,inv_mul_eq_one]
    rfl
  · simp only [orient,↓reduceIte,map_mul,map_inv,inv_eq_one,inv_mul_eq_one]
    rfl

def FlagOrder.join (s : Separates L) (o : FlagOrder L rev) (u : FlagOrder M rev) :
    FlagOrder (joined L M) rev :=
  letI := o.order
  letI := u.order
  letI := o.left
  letI := u.left
  letI := o.right
  letI := u.right
  { order := inferInstance
    left := inferInstance
    right := inferInstance
    cmp := fun x y => by rw [before_joined s,o.cmp,u.cmp,Prod.Lex.lt_iff] }

abbrev Z := Multiplicative ℤ

def integerOrder (rev : Bool) : FlagOrder [MonoidHom.id Z] rev := by
  cases rev
  · refine ⟨inferInstanceAs (LinearOrder Zᵒᵈ),inferInstanceAs (MulLeftMono Zᵒᵈ),
      inferInstanceAs (MulRightMono Zᵒᵈ),fun u v => ?_⟩
    change Falls [MonoidHom.id Z] (u⁻¹*v) ↔ v.toAdd < u.toAdd
    simp only [Falls,ht,MonoidHom.id_apply,toAdd_inv,toAdd_mul]
    simp only [and_false,or_false]
    rw [add_comm,← sub_eq_add_neg]
    rw [sub_neg]
  · refine ⟨inferInstanceAs (LinearOrder Z),inferInstanceAs (MulLeftMono Z),
      inferInstanceAs (MulRightMono Z),fun u v => ?_⟩
    change Falls [MonoidHom.id Z] (u⁻¹*v)⁻¹ ↔ u.toAdd < v.toAdd
    simp only [Falls,ht,MonoidHom.id_apply,toAdd_inv,toAdd_mul]
    simp only [and_false,or_false]
    rw [add_comm,← sub_eq_add_neg]
    rw [neg_lt_zero,sub_pos]

structure Direction (H : Subgroup G) where
  Q : Type
  group : CommGroup Q
  π : H →* Q
  flag : List (Character Q)
  orders : ∀ rev : Bool, FlagOrder flag rev

attribute [instance] Direction.group

namespace Direction

def integer (f : Character H) : Direction H :=
  ⟨Z,inferInstance,f,[MonoidHom.id Z],integerOrder⟩

def prod (u v : Direction H) : Direction H :=
  ⟨u.Q ×ₗ v.Q,inferInstance,pair u.π v.π,joined u.flag v.flag,fun rev =>
    FlagOrder.join (u.orders false).separates (u.orders rev) (v.orders rev)⟩

def pull (u : Direction H) {V : Subgroup G} (h : V ≤ H) : Direction V :=
  ⟨u.Q,u.group,u.π.comp (Subgroup.inclusion h),u.flag,u.orders⟩

lemma prod_eq (u v : Direction H) (x : H) :
    (prod u v).π x = 1 ↔ u.π x = 1 ∧ v.π x = 1 := by
  change toLex (u.π x,v.π x) = toLex (1,1) ↔ _
  rw [toLex.injective.eq_iff,Prod.mk.injEq]

def fromList : List (Character H) → Direction H
  | [] => integer 1
  | f::L => prod (integer f) (fromList L)

lemma fromList_ker (L : List (Character H)) (x : H) :
    (fromList L).π x = 1 ↔ ∀ f ∈ L, f x = 1 := by
  induction L with
  | nil => exact iff_of_true rfl (fun _ h => (List.not_mem_nil h).elim)
  | cons f L ih =>
    rw [fromList,prod_eq,ih]
    simp only [List.mem_cons,forall_eq_or_imp]
    rfl

def rational (H : Subgroup G) [Group.FG H] : Direction H :=
  fromList (characters H).choose

theorem rational_ker (H : Subgroup G) [Group.FG H] (x : H) :
    (rational H).π x = 1 ↔ (x : G) ∈ ann H := by
  rw [rational,fromList_ker,mem_ann]
  constructor
  · intro h f
    obtain ⟨k,hk,e⟩ := (characters H).choose_spec x h
    exact char_kills f hk e
  exact fun h f _ => h f

end Direction

variable [Group.FG G]

def nextMap (A : RFRS G) (i : ℕ) :=
  ((Direction.rational (A.H i)).pull (refine_sub A i)).π

lemma next_ker (A : RFRS G) (i : ℕ) :
    kernel (nextMap A i) = refineGroup A (i+1) := by
  ext g
  constructor
  · intro hg
    let x := Subgroup.inclusion (refine_sub A i) (⟨g,kernel_le _ hg⟩ : refineGroup A i)
    exact (Direction.rational_ker _ x).mp ((mem_kernel (nextMap A i) ⟨g,kernel_le _ hg⟩).mp hg)
  intro hg
  let y : refineGroup A i := ⟨g,refine_down A i hg⟩
  exact (mem_kernel (nextMap A i) y).mpr
    ((Direction.rational_ker _ (Subgroup.inclusion (refine_sub A i) y)).mpr hg)

def filtration (A : RFRS G) : Filtration A where
  K := refineGroup A
  start := rfl
  sub := refine_sub A
  normal := refine_normal A
  P i := (nextMap A i).range
  comm i := inferInstance
  σ i := (nextMap A i).rangeRestrict
  onto i := MonoidHom.rangeRestrict_surjective _
  ker i := by
    rw [← next_ker A i]
    unfold kernel
    congr 1
    ext g
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end TwoLink.Algebra.Published.OS
