module

public import TwoLink.External.SingularSupport
public import TwoLink.External.SingularRepresent

/-!
# Mayer–Vietoris for integral singular homology

For a cover by two open sets the connecting map sends the class of
a small cycle a+b to the class of the boundary of a, regarded as a
chain in the intersection. Subdivision supplies representatives and
small fillings. This proves independence of all choices and exactness
in the original homology groups, including degree zero.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cover

open Function

variable {X : Type} [TopologicalSpace X] (C : Cover X) {n : ℕ}

def paste (a : Chain n C.U) (b : Chain n C.V) : Chain n X :=
  push n (.subtypeVal C.U) a + push n (.subtypeVal C.V) b

lemma paste_add (a c : Chain n C.U) (b e : Chain n C.V) :
    C.paste (a+c) (b+e) = C.paste a b + C.paste c e := by
  unfold paste
  rw [map_add,map_add]
  abel

lemma paste_sub (a c : Chain n C.U) (b e : Chain n C.V) :
    C.paste (a-c) (b-e) = C.paste a b - C.paste c e := by
  unfold paste
  rw [map_sub,map_sub]
  abel

lemma paste_cancel (z : Chain n C.W) : C.paste (push n C.left z) (-(push n C.right z)) = 0 := by
  rw [paste,C.left_push,map_neg,C.right_push,add_neg_cancel]

lemma d_paste (a : Chain (n+1) C.U) (b : Chain (n+1) C.V) :
    d n (C.paste a b) = C.paste (d n a) (d n b) := by rw [paste,map_add,d_push,d_push,paste]

lemma paste_small (a : Chain n C.U) (b : Chain n C.V) : Small C.pieces (C.paste a b) :=
  C.small (Inside.included _) (Inside.included _)

lemma paste_of_small {c : Chain n X} (h : Small C.pieces c) :
    ∃ a b, C.paste a b = c := by
  obtain ⟨x,y,hx,hy,rfl⟩ := C.split h
  obtain ⟨a,rfl⟩ := hx.lift
  obtain ⟨b,rfl⟩ := hy.lift
  exact ⟨a,b,rfl⟩

theorem paste_zero {a : Chain n C.U} {b : Chain n C.V} (h : C.paste a b = 0) :
    ∃ z, a = push n C.left z ∧ b = -push n C.right z := by
  have he : push n (.subtypeVal C.U) a = -push n (.subtypeVal C.V) b :=
    eq_neg_of_add_eq_zero_left h
  have hv : Inside C.V (push n (.subtypeVal C.U) a) := he.symm ▸ (Inside.included b).neg
  obtain ⟨z,hz⟩ := ((Inside.included a).inter hv).lift
  refine ⟨z,?_,?_⟩
  · apply push_injective n (f := .subtypeVal C.U) Subtype.val_injective
    rw [C.left_push]
    exact hz.symm
  apply push_injective n (f := .subtypeVal C.V) Subtype.val_injective
  rw [map_neg,C.right_push,hz,he,neg_neg]

lemma left_injective (n : ℕ) : Injective (push n C.left) :=
  push_injective _ fun _ _ h => Subtype.ext (congrArg (fun u : C.U => (u : X)) h)

lemma right_injective (n : ℕ) : Injective (push n C.right) :=
  push_injective _ fun _ _ h => Subtype.ext (congrArg (fun v : C.V => (v : X)) h)

lemma left_rep {z : Chain n C.W} {v : Ambient.H n C.U}
    (h : Represents (push n C.left z) v) : ∃ y, Represents z y := by
  cases n with
  | zero => exact ⟨_,represents_zero_dim _⟩
  | succ n =>
    have hz : d n z = 0 := by
      apply C.left_injective n
      rw [← d_push,h.cycle,map_zero]
    exact ⟨_,represents_class (⟨z,hz⟩ : Cycles n C.W)⟩

lemma paste_fill {a : Chain n C.U} {b : Chain n C.V} (h : Represents (C.paste a b) 0) :
    ∃ c e, C.paste (d n c) (d n e) = C.paste a b := by
  obtain ⟨w,hw⟩ := h.zero_iff.mp rfl
  obtain ⟨v,hv,he⟩ := small_filling C.isOpen C.covered w (hw.symm ▸ C.paste_small a b)
  obtain ⟨c,e,rfl⟩ := C.paste_of_small hv
  exact ⟨c,e,(C.d_paste c e).symm.trans (he.trans hw)⟩

def Connect (x : Ambient.H (n+1) X) (y : Ambient.H n C.W) : Prop :=
  ∃ (a : Chain (n+1) C.U) (b : Chain (n+1) C.V) (z : Chain n C.W),
    Represents (C.paste a b) x ∧ Represents z y ∧ d n a = push n C.left z ∧
      d n b = -push n C.right z

lemma connect_exists (x : Ambient.H (n+1) X) : ∃ y, C.Connect x y := by
  obtain ⟨c,hc,rfl⟩ := small_representative C.isOpen C.covered x
  obtain ⟨a,b,he⟩ := C.paste_of_small hc
  have hd : C.paste (d n a) (d n b) = 0 := by rw [← C.d_paste,he,cycle_d]
  obtain ⟨z,hz,ht⟩ := C.paste_zero hd
  have hr : Represents (push n C.left z) 0 := hz ▸ represents_boundary a
  obtain ⟨y,hy⟩ := C.left_rep hr
  exact ⟨y,a,b,z,he.symm ▸ represents_class c,hy,hz,ht⟩

variable {C} {x x' : Ambient.H (n+1) X} {y y' : Ambient.H n C.W}

namespace Connect

lemma add (h : C.Connect x y) (k : C.Connect x' y') : C.Connect (x+x') (y+y') := by
  obtain ⟨a,b,z,hx,hy,ha,hb⟩ := h
  obtain ⟨c,e,w,hx',hy',hc,he⟩ := k
  refine ⟨a+c,b+e,z+w,by rw [C.paste_add]; exact hx.add hx',hy.add hy',?_,?_⟩
  · rw [map_add,map_add,ha,hc]
  rw [map_add,map_add,hb,he,neg_add]

lemma sub (h : C.Connect x y) (k : C.Connect x' y') : C.Connect (x-x') (y-y') := by
  obtain ⟨a,b,z,hx,hy,ha,hb⟩ := h
  obtain ⟨c,e,w,hx',hy',hc,he⟩ := k
  refine ⟨a-c,b-e,z-w,by rw [C.paste_sub]; exact hx.sub hx',hy.sub hy',?_,?_⟩
  · rw [map_sub,map_sub,ha,hc]
  rw [map_sub,map_sub,hb,he]
  abel

lemma zero (h : C.Connect (0 : Ambient.H (n+1) X) y) : y = 0 := by
  obtain ⟨a,b,z,hx,hy,ha,_⟩ := h
  obtain ⟨c,e,he⟩ := C.paste_fill hx
  obtain ⟨w,hw,_⟩ := C.paste_zero
    (show C.paste (a-d _ c) (b-d _ e) = 0 by rw [C.paste_sub,he,sub_self])
  apply hy.zero_iff.mpr
  refine ⟨w,C.left_injective n ?_⟩
  rw [← d_push,← hw,map_sub,d_d,sub_zero,ha]

lemma unique (h : C.Connect x y) (k : C.Connect x y') : y = y' := by
  have e := h.sub k
  rw [sub_self] at e
  exact sub_eq_zero.mp e.zero

end Connect

variable (C)

def δ (n : ℕ) : Ambient.H (n+1) X →+ Ambient.H n C.W :=
  AddMonoidHom.mk' (fun z => (C.connect_exists z).choose) fun a b =>
    (C.connect_exists _).choose_spec.unique
      ((C.connect_exists a).choose_spec.add (C.connect_exists b).choose_spec)

lemma connects (x : Ambient.H (n+1) X) : C.Connect x (C.δ n x) := (C.connect_exists x).choose_spec


/-- Exactness at homology of the intersection. -/
theorem mem_range_δ (y : Ambient.H n C.W) :
    y ∈ (C.δ n).range ↔ Ambient.push n C.left y = 0 ∧ Ambient.push n C.right y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,b,z,_,hy,ha,hb⟩ := C.connects x
    exact ⟨(hy.push _).zero_iff.mpr ⟨a,ha⟩,
      (hy.push _).zero_iff.mpr ⟨-b,by rw [map_neg,hb,neg_neg]⟩⟩
  rintro ⟨hl,hr⟩
  obtain ⟨z,hz⟩ := represented y
  obtain ⟨a,ha⟩ := (hz.push _).zero_iff.mp hl
  obtain ⟨b,hb⟩ := (hz.push _).zero_iff.mp hr
  have he : d n (C.paste a (-b)) = 0 := by
    rw [C.d_paste,ha,map_neg,hb,C.paste_cancel]
  let c : Cycles n X := ⟨_,he⟩
  exact ⟨classOf n c,(C.connects _).unique
    ⟨a,-b,z,represents_class c,hz,ha,by rw [map_neg,hb]⟩⟩

/-- Exactness at the homology of the whole space. -/
theorem δ_eq_zero (x : Ambient.H (n+1) X) :
    C.δ n x = 0 ↔ ∃ u v, x = Ambient.push (n+1) (.subtypeVal C.U) u +
      Ambient.push (n+1) (.subtypeVal C.V) v := by
  constructor
  · intro e
    obtain ⟨a,b,z,hx,hy,ha,hb⟩ := C.connects x
    obtain ⟨w,rfl⟩ := hy.zero_iff.mp e
    have hu : d n (a - push (n+1) C.left w) = 0 := by rw [map_sub,d_push,ha,sub_self]
    have hv : d n (b + push (n+1) C.right w) = 0 := by rw [map_add,d_push,hb,neg_add_cancel]
    let u : Cycles n C.U := ⟨_,hu⟩
    let v : Cycles n C.V := ⟨_,hv⟩
    refine ⟨classOf n u,classOf n v,hx.unique ?_⟩
    have he : C.paste u.val v.val = C.paste a b := by
      change C.paste (a - push _ C.left w) (b + push _ C.right w) = _
      rw [paste,paste,map_sub,map_add,C.left_push,C.right_push]
      abel
    rw [← he]
    exact ((represents_class u).push _).add ((represents_class v).push _)
  rintro ⟨u,v,rfl⟩
  obtain ⟨a,ha⟩ := represented u
  obtain ⟨b,hb⟩ := represented v
  exact (C.connects _).unique ⟨a,b,0,(ha.push _).add (hb.push _),Represents.zero,
    by rw [ha.cycle,map_zero],by rw [hb.cycle,map_zero,neg_zero]⟩

/-- Exactness at the direct sum of the two pieces. -/
theorem sum_eq_zero (u : Ambient.H n C.U) (v : Ambient.H n C.V) :
    Ambient.push n (.subtypeVal C.U) u + Ambient.push n (.subtypeVal C.V) v = 0 ↔
      ∃ y, u = Ambient.push n C.left y ∧ v = -Ambient.push n C.right y := by
  constructor
  · intro e
    obtain ⟨a,ha⟩ := represented u
    obtain ⟨b,hb⟩ := represented v
    have h : Represents (C.paste a b) 0 := by
      rw [← e]
      exact (ha.push _).add (hb.push _)
    obtain ⟨c,f,hf⟩ := C.paste_fill h
    obtain ⟨z,hz,ht⟩ := C.paste_zero (show C.paste (a-d _ c) (b-d _ f) = 0 by
      rw [C.paste_sub,hf,sub_self])
    have hu := ha.sub (represents_boundary c)
    have hv := hb.sub (represents_boundary f)
    rw [hz,sub_zero] at hu
    rw [ht,sub_zero] at hv
    obtain ⟨y,hy⟩ := C.left_rep hu
    exact ⟨y,hu.unique (hy.push _),hv.unique (hy.push _).neg⟩
  rintro ⟨y,rfl,rfl⟩
  rw [map_neg,← Ambient.push_comp,← Ambient.push_comp]
  exact add_neg_cancel _

lemma δ_injective [Subsingleton (Ambient.H (n+1) C.U)] [Subsingleton (Ambient.H (n+1) C.V)] :
    Injective (C.δ n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨u,v,rfl⟩ := (C.δ_eq_zero x).mp hx
  rw [Subsingleton.elim u 0,Subsingleton.elim v 0,map_zero,map_zero,add_zero]

def equiv [Subsingleton (Ambient.H (n+1) C.U)] [Subsingleton (Ambient.H (n+1) C.V)]
    [Subsingleton (Ambient.H n C.U)] [Subsingleton (Ambient.H n C.V)] :
    Ambient.H (n+1) X ≃+ Ambient.H n C.W :=
  AddEquiv.ofBijective (C.δ n) ⟨C.δ_injective,fun y =>
    (C.mem_range_δ y).mpr ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩

end TwoLink.Singular.Cover
