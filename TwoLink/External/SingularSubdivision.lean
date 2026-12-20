module

public import TwoLink.External.SingularCone

/-!
# Barycentric subdivision and its chain homotopy

The universal chains in a simplex give natural transformations on
all singular chains by postcomposition. Coning the subdivided boundary
constructs the subdivision. Coning the residual cycle in the same
simplex gives a natural chain homotopy to the identity.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m k : ℕ}

def act (u : Chain k (Delta n)) : Chain n X →+ Chain k X :=
  lift fun σ => push k σ u

lemma act_single (u : Chain k (Delta n)) (σ : Simplex n X) :
    act u (single σ) = push k σ u := lift_single _ _

lemma act_push (u : Chain k (Delta n)) (f : C(X,Y)) (c : Chain n X) :
    act u (push n f c) = push k f (act u c) := by
  have e : (act u).comp (push n f) = (push k f).comp (act u) := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,push_single,act_single,act_single,
      push_comp]
  exact DFunLike.congr_fun e c

lemma straight_act {u : Chain k (Delta n)} {c : Chain n (Delta m)}
    (hu : On Straight u) (hc : On Straight c) : On Straight (act u c) := by
  apply On.map
  intro σ hσ
  rw [act_single]
  exact straight_push (hc _ hσ) hu

def standard (n : ℕ) : Chain n (Delta n) := single (ContinuousMap.id _)

lemma push_standard (σ : Simplex n X) : push n σ (standard n) = single σ := by
  rw [standard,push_single,ContinuousMap.comp_id]

lemma straight_standard (n : ℕ) : On Straight (standard n) := On.single_of (straight_id n)

def subdiv : (n : ℕ) → Chain n (Delta n)
  | 0 => standard 0
  | n+1 => cone n (center (n+1)) (act (subdiv n) (d n (standard (n+1))))

def sd (n : ℕ) : Chain n X →+ Chain n X := act (subdiv n)

lemma sd_single (σ : Simplex n X) : sd n (single σ) = push n σ (subdiv n) := act_single _ _

lemma sd_push (f : C(X,Y)) (c : Chain n X) : sd n (push n f c) = push n f (sd n c) :=
  act_push _ _ _

lemma sd_zero (c : Chain 0 X) : sd 0 c = c := by
  have e : sd 0 (X := X) = AddMonoidHom.id _ := by
    apply chain_ext
    intro σ
    rw [sd_single,subdiv,push_standard]
    rfl
  exact DFunLike.congr_fun e c

lemma straight_subdiv (n : ℕ) : On Straight (subdiv n) := by
  cases n with
  | zero => exact straight_standard _
  | succ n => rw [subdiv]; exact straight_cone _ _

lemma straight_sd {c : Chain n (Delta m)} (h : On Straight c) : On Straight (sd n c) :=
  straight_act (straight_subdiv _) h

lemma d_sd_of (e : d n (subdiv (n+1)) = sd n (d n (standard (n+1))))
    (c : Chain (n+1) X) : d n (sd (n+1) c) = sd n (d n c) := by
  have h : (d n).comp (sd (n+1) (X := X)) = (sd n).comp (d n) := by
    apply chain_ext
    intro σ
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,sd_single,d_push,e,
      ← sd_push,← d_push,push_standard]
  exact DFunLike.congr_fun h c

lemma d_subdiv (n : ℕ) : d n (subdiv (n+1)) = sd n (d n (standard (n+1))) := by
  rw [subdiv]
  change d n (cone n _ (sd n _)) = _
  have hs := straight_sd (straight_d (straight_standard (n+1)))
  cases n with
  | zero =>
    rw [d_cone_zero _ hs,sd_zero,augmentation_d,zero_smul,sub_zero]
  | succ n =>
    rw [d_cone _ hs,d_sd_of (d_subdiv n),d_d,map_zero,map_zero,sub_zero]

theorem d_sd (c : Chain (n+1) X) : d n (sd (n+1) c) = sd n (d n c) :=
  d_sd_of (d_subdiv _) c

def prism : (n : ℕ) → Chain (n+1) (Delta n)
  | 0 => 0
  | n+1 => cone (n+1) (center (n+1))
      (standard (n+1) - subdiv (n+1) - act (prism n) (d n (standard (n+1))))

def homotopy (n : ℕ) : Chain n X →+ Chain (n+1) X := act (prism n)

lemma homotopy_single (σ : Simplex n X) :
    homotopy n (single σ) = push (n+1) σ (prism n) := act_single _ _

lemma homotopy_push (f : C(X,Y)) (c : Chain n X) :
    homotopy n (push n f c) = push (n+1) f (homotopy n c) := act_push _ _ _

lemma homotopy_zero (c : Chain 0 X) : homotopy 0 c = 0 := by
  have e : homotopy 0 (X := X) = 0 := by
    apply chain_ext
    intro σ
    rw [homotopy_single,prism,map_zero]
    rfl
  exact DFunLike.congr_fun e c

lemma straight_prism (n : ℕ) : On Straight (prism n) := by
  cases n with
  | zero => exact On.zero
  | succ n => rw [prism]; exact straight_cone _ _

lemma d_homotopy_of (h : d (n+1) (prism (n+1)) =
    standard (n+1) - subdiv (n+1) - homotopy n (d n (standard (n+1)))) (c : Chain (n+1) X) :
    d (n+1) (homotopy (n+1) c) = c - sd (n+1) c - homotopy n (d n c) := by
  have he : (d (n+1)).comp (homotopy (n+1) (X := X)) =
      (AddMonoidHom.id _ - sd (n+1)) - (homotopy n).comp (d n) := by
    apply chain_ext
    intro σ
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
      homotopy_single,sd_single]
    rw [d_push,h,map_sub,map_sub,← homotopy_push,← d_push,push_standard]
  exact DFunLike.congr_fun he c

lemma d_prism (n : ℕ) :
    d (n+1) (prism (n+1)) =
      standard (n+1) - subdiv (n+1) - homotopy n (d n (standard (n+1))) := by
  rw [prism]
  have hs := ((straight_standard (n+1)).sub (straight_subdiv _)).sub
    (straight_act (straight_prism n) (straight_d (straight_standard _)))
  rw [d_cone _ hs]
  refine sub_eq_self.mpr ?_
  refine (congrArg (cone _ _) ?_).trans (map_zero _)
  rw [map_sub,map_sub,d_subdiv]
  change _ - d n (homotopy n _) = _
  cases n with
  | zero => rw [sd_zero,homotopy_zero,map_zero,sub_self,sub_zero]
  | succ n => rw [d_homotopy_of (d_prism n),d_d,map_zero,sub_zero,sub_self]

theorem d_homotopy (c : Chain (n+1) X) :
    d (n+1) (homotopy (n+1) c) = c - sd (n+1) c - homotopy n (d n c) :=
  d_homotopy_of (d_prism _) c

end TwoLink.Singular
