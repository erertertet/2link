module

public import TwoLink.Adapted

/-!
# Crossed functions for permutation actions
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra

variable {G X L Y : Type} [Group G] [MulAction G X] [Group L]

def translates (G X L : Type) [Group G] [MulAction G X] [Group L] :
    G →* MulAut (X → L) where
  toFun g := {
    toFun := fun f x => f (g⁻¹ • x)
    invFun := fun f x => f (g • x)
    left_inv := fun f => by funext x; simp
    right_inv := fun f => by funext x; simp
    map_mul' := fun _ _ => rfl
  }
  map_one' := by
    ext f x
    change f ((1 : G)⁻¹ • x) = f x
    rw [inv_one,one_smul]
  map_mul' g h := by
    ext f x
    change f ((g*h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

def Crossed (a : G → X → L) : Prop :=
  ∀ g h x, a (g*h) x = a g x * a h (g⁻¹ • x)

namespace Crossed

abbrev Target (G X L : Type) [Group G] [MulAction G X] [Group L] :=
  (X → L) ⋊[translates G X L] G

def total {T : Type} [Group T] (j : T →* G) (a : T → X → L)
    (h : ∀ g k x, a (g*k) x = a g x * a k ((j g)⁻¹ • x)) : T →* Target G X L :=
  MonoidHom.mk' (fun g => ⟨a g,j g⟩) fun g k =>
    SemidirectProduct.ext (funext (h g k)) (map_mul j g k)

variable {B : Subgroup G} {z : Y → G}

lemma extend (h : FreeOver B z) (a : B → X → L)
    (ha : ∀ g k x, a (g*k) x = a g x * a k ((g : G)⁻¹ • x)) (u : Y → X → L) :
    ∃ r : G → X → L, Crossed r ∧ (∀ (b : B) x, r b x = a b x) ∧
      ∀ y x, r (z y) x = u y x := by
  obtain ⟨f,hf,hu⟩ := h.lift _ (total B.subtype a ha) (fun y => ⟨u y,z y⟩)
  have hp : SemidirectProduct.rightHom.comp f = MonoidHom.id G := by
    apply h.ext
    · intro b
      rw [MonoidHom.comp_apply, hf]
      rfl
    · intro y
      rw [MonoidHom.comp_apply, hu]
      rfl
  refine ⟨fun g => (f g).left,?_,fun b x => ?_,fun y x => ?_⟩
  · intro g k x
    dsimp only
    rw [map_mul, SemidirectProduct.mul_left, show (f g).right = g from DFunLike.congr_fun hp g]
    rfl
  · dsimp only
    rw [hf]
    rfl
  · dsimp only
    rw [hu]

lemma unique (h : FreeOver B z) {u v : G → X → L} (hu : Crossed u) (hv : Crossed v)
    (hb : ∀ (b : B) x, u b x = v b x) (hz : ∀ y x, u (z y) x = v (z y) x) : u = v := by
  have he : total (MonoidHom.id G) u hu = total (MonoidHom.id G) v hv :=
    h.ext _ _ _ (fun b => SemidirectProduct.ext (funext (hb b)) rfl)
      (fun y => SemidirectProduct.ext (funext (hz y)) rfl)
  exact funext fun g => congrArg SemidirectProduct.left (DFunLike.congr_fun he g)

variable {C : Subgroup G}

def restrict (r : G → G ⧸ C → L) (h : Crossed r) : C →* L :=
  MonoidHom.mk' (fun c => r c (origin C)) fun x y => by
    rw [Subgroup.coe_mul, h, fix_origin (C.inv_mem x.property)]

lemma restrict_conj (r : G → G ⧸ C → L) (h : Crossed r) {g b : G}
    (hb : r b (g⁻¹ • origin C) = 1) (hc : g*b*g⁻¹ ∈ C) :
    restrict r h ⟨_,hc⟩ = 1 := by
  have h1 : r 1 (origin C) = 1 := by
    have hr := h 1 1 (origin C)
    rw [one_mul, inv_one, one_smul] at hr
    exact mul_left_cancel (hr.symm.trans (mul_one _).symm)
  have h0 := h g g⁻¹ (origin C)
  rw [mul_inv_cancel, h1] at h0
  have he := fix_origin (C.inv_mem hc)
  rw [mul_inv_rev, inv_inv, mul_smul] at he
  have hfix := (eq_inv_smul_iff.mpr he)
  change r (g*b*g⁻¹) (origin C) = 1
  rw [h, h, hb, mul_one, hfix, ← h0]

end Crossed
end TwoLink.Algebra
