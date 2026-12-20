module

public import TwoLink.External.SingularCap

/-!
# Cap products on homology and the connecting map

A cap operation induced by a fixed integral two-cocycle is natural for
pushforward with pulled-back coefficients. The connecting map of a
binary cover commutes with it, with no sign in even degree.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular.Cap

open Convexity
open Ambient (H)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {n : ℕ}

lemma Cocycle.pull_comp (u : Cocycle Z) (g : C(Y,Z)) (f : C(X,Y)) :
    (u.pull g).pull f = u.pull (g.comp f) := by
  have h : (u.eval.comp (push 2 g)).comp (push 2 f) = u.eval.comp (push 2 (g.comp f)) := by
    ext a
    simp only [AddMonoidHom.comp_apply,push_comp]
  unfold pull
  congr

def gives (u : Cocycle X) (x : H (n+2) X) (y : H n X) : Prop :=
  ∀ a, Represents a x → Represents (cap u n a) y

lemma gives_unique {u : Cocycle X} {x : H (n+2) X} {y z : H n X}
    (h : gives u x y) (k : gives u x z) : y = z := by
  obtain ⟨a,ha⟩ := represented x
  exact (h a ha).unique (k a ha)

theorem gives_exists (u : Cocycle X) (x : H (n+2) X) : ∃ y : H n X, gives u x y := by
  obtain ⟨a,ha⟩ := represented x
  have h : ∃ y, Represents (cap u n a) y := by
    cases n with
    | zero => exact ⟨_,represents_zero_dim _⟩
    | succ n =>
      have hc : d n (cap u (n+1) a) = 0 := by rw [← cap_d,ha.cycle,map_zero]
      exact ⟨_,represents_class ⟨_,hc⟩⟩
  obtain ⟨y,hy⟩ := h
  refine ⟨y,?_⟩
  intro b hb
  obtain ⟨w,hw⟩ := (ha.eq_iff hb).mp rfl
  exact Eq.trans hy ((project_eq _ _).mpr ⟨cap u (n+1) w,by rw [← cap_d,hw,map_sub]⟩)

def act (u : Cocycle X) (n : ℕ) : H (n+2) X →+ H n X where
  toFun x := (gives_exists u x).choose
  map_zero' := by
    have he := (gives_exists (n:=n) u 0).choose_spec 0 Represents.zero
    rw [map_zero] at he
    exact he.unique Represents.zero
  map_add' x y := by
    obtain ⟨a,ha⟩ := represented x
    obtain ⟨b,hb⟩ := represented y
    have he := (gives_exists (n:=n) u (x+y)).choose_spec _ (ha.add hb)
    rw [map_add] at he
    exact he.unique (((gives_exists u x).choose_spec _ ha).add
      ((gives_exists u y).choose_spec _ hb))

lemma act_rep (u : Cocycle X) {x : H (n+2) X} {a : Chain (n+2) X}
    (ha : Represents a x) : Represents (cap u n a) (act u n x) :=
  (gives_exists u x).choose_spec _ ha

theorem act_natural (u : Cocycle Y) (f : C(X,Y)) (x : H (n+2) X) :
    act u n (Ambient.push _ f x) = Ambient.push n f (act (u.pull f) n x) := by
  obtain ⟨a,ha⟩ := represented x
  have h := act_rep u (ha.push f)
  rw [cap_natural] at h
  exact h.unique ((act_rep (u.pull f) ha).push _)

theorem act_connect (u : Cocycle X) (C : Cover X) (x : H (n+3) X) :
    C.δ n (act u (n+1) x) = act (u.pull (.subtypeVal C.W)) n (C.δ (n+2) x) := by
  obtain ⟨a,b,z,hx,hz,ha,hb⟩ := C.connects x
  refine (C.connects _).unique ⟨cap (u.pull (.subtypeVal C.U)) _ a,
    cap (u.pull (.subtypeVal C.V)) _ b,cap (u.pull (.subtypeVal C.W)) _ z,
    ?_,act_rep _ hz,?_,?_⟩
  · have h := act_rep u hx
    rw [Cover.paste,map_add,cap_natural,cap_natural] at h
    exact h
  · rw [← cap_d,ha,cap_natural,Cocycle.pull_comp]
    rfl
  rw [← cap_d,hb,map_neg,cap_natural,Cocycle.pull_comp]
  rfl

lemma front_zero (σ : Simplex 2 X) : front (n:=0) σ = σ := by
  apply ContinuousMap.ext
  intro x
  exact congrArg σ (StdSimplex.map_id x)

theorem constant_zero (u : Cocycle X) (y : Y) {x : H 2 X} {a : Chain 2 X}
    (ha : Represents a x) :
    Ambient.push 0 (.const X y) (act u 0 x) = u.eval a • pt y := by
  have h : ((Ambient.push 0 (.const X y)).comp classZero).comp (cap u 0) =
      (zmultiplesHom _ (pt y)).comp u.eval := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,cap_single,
      front_zero,push_classZero,map_zsmul,map_zsmul,push_single,zmultiplesHom_apply]
    rfl
  rw [(act_rep u ha).unique (represents_zero_dim _)]
  exact DFunLike.congr_fun h a

end TwoLink.Singular.Cap
