module

public import TwoLink.External.ThomPropagation
public import TwoLink.External.HurLabels

/-!
# Extending periods from an incoming complement

Injectivity on the abelianization of the fundamental group suffices.
First extend the periods into injective coefficients. A final correction
by a function on vertices makes the extension agree on edges themselves.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Thom

open Singular Hur FundamentalGroup FiniteCover CategoryTheory Set
open Path.Homotopic.Quotient renaming mk → pathClass

variable {X Y A G P : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup A] [Group G] [Group P] {J : ModuleCat.{0} ℤ}
    [Injective J] {x : X} {y : Y}

theorem extend_character (u : G →* P)
    (hu : Function.Injective (Group.Abelianization.map u)) (b : G →* Multiplicative J) :
    ∃ g : P →* Multiplicative J, ∀ t, g (u t) = b t := by
  let i := Group.Abelianization.map u
  have hi : Function.Injective i.toAdditive := fun _ _ h => hu h
  obtain ⟨g,hg⟩ := extend i.toAdditive hi (Group.Abelianization.lift b).toAdditiveLeft
  let f := MonoidHom.toAdditiveLeft.symm g
  refine ⟨f.comp Group.Abelianization.of,fun t => ?_⟩
  rw [MonoidHom.comp_apply,← Group.Abelianization.map_of,← Group.Abelianization.lift_apply_of b t]
  exact congrArg Multiplicative.ofAdd (hg (Additive.ofMul (Group.Abelianization.of t)))

def periods {b : Simplex 1 X → A} (h : OneCocycle b) (x : X) :
    FundamentalGroup X x →* Multiplicative A where
  toFun g := Multiplicative.ofAdd (h.val g.toPath)
  map_one' := congrArg Multiplicative.ofAdd (h.refl x)
  map_mul' p q := congrArg Multiplicative.ofAdd ((h.val_trans q.toPath p.toPath).trans
    (add_comm _ _))

variable [PathConnectedSpace Y]

def cochain (φ : FundamentalGroup Y y →* Multiplicative A) (e : Simplex 1 Y) :=
  (φ (label (MulEquiv.refl (FundamentalGroup Y y)) e)).toAdd

theorem cochain_closed (φ : FundamentalGroup Y y →* Multiplicative A) :
    OneCocycle (cochain φ) := by
  intro σ _
  have h (u v : Multiplicative A) : (u * v).toAdd = u.toAdd + v.toAdd := rfl
  rw [δ,cochain,cochain,cochain,label_mul,map_mul φ,h]
  abel

theorem cochain_loop (φ : FundamentalGroup Y y →* Multiplicative A) (p : Path y y) :
    cochain φ (edge p) = (φ (fromPath (pathClass p))).toAdd := by
  rw [cochain,label_edge]
  let u := fromPath (pathClass (ray y y))
  change (φ (u⁻¹ * (fromPath (pathClass p) * u))).toAdd = _
  rw [map_mul φ,map_mul φ,map_inv φ,mul_comm (φ (fromPath (pathClass p))),inv_mul_cancel_left]

theorem extend_one [PathConnectedSpace X] {u : C(X,Y)} (hu : Function.Injective u)
    (hi : Function.Injective (Group.Abelianization.map (FundamentalGroup.map u x)))
    {b : Simplex 1 X → J} (hb : OneCocycle b) :
    ∃ p, OneCocycle p ∧ pull p u = b := by
  obtain ⟨φ,hφ⟩ := extend_character _ hi (periods hb x)
  let a := cochain φ
  have ha : OneCocycle a := cochain_closed φ
  have he : OneCocycle (pull a u - b) := by
    intro σ _
    rw [δ_sub,δ_pull,ha _ (subset_univ _),hb _ (subset_univ _),sub_zero]
  obtain ⟨t,ht⟩ := he.potential x (fun p => by
    rw [Pi.sub_apply,sub_eq_zero]
    change cochain φ (edge (p.map u.continuous)) = _
    rw [cochain_loop]
    exact congrArg Multiplicative.toAdd (hφ (fromPath (pathClass p))))
  let r : Y → J := Function.extend u t 0
  have hr (x : X) : r (u x) = t x := hu.extend_apply _ _ _
  refine ⟨a - diff r,fun σ _ => ?_,funext fun e => ?_⟩
  · rw [δ_sub,ha _ (subset_univ _),δ_diff,sub_zero]
  · have h := ht e
    rw [Pi.sub_apply,pull,diff] at h
    rw [pull,Pi.sub_apply,diff,ContinuousMap.comp_apply,ContinuousMap.comp_apply,hr,hr]
    rw [← show a (u.comp e) - b e = _ from h]
    abel

section

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [PathConnectedSpace X]

/-- The square consists of an incoming end i and an open complement k,
with intersection parameterized by u into the complement. -/
theorem align {i : C(U,V)} {k : C(Y,V)} {u : C(X,Y)}
    (hi : Topology.IsEmbedding i) (hk : Topology.IsEmbedding k)
    (hu : Topology.IsEmbedding u)
    (hr : range i ∩ range k = range (k.comp u))
    (ha : Function.Injective (Group.Abelianization.map (FundamentalGroup.map u x)))
    (hs : Subsingleton (Ambient.H₂ U)) {c : Chain 2 V →+ J}
    (hc : Closed c) (hv : Vanish c (range k)) :
    ∃ b, Vanish (adjust c b) (range k) ∧ Relative (adjust c b) (range k) (range i) := by
  obtain ⟨p,hp⟩ := primitive_contractible hi c hc hs
  have he := (hp.restrict hv).comp (k.comp u) hr.symm.subset
  obtain ⟨q,hq,huq⟩ := extend_one hu.injective ha he
  obtain ⟨b,hb⟩ := extend_simplex hk.injective q
  refine ⟨b,?_,p - b,?_,?_⟩
  · intro σ hσ
    obtain ⟨τ,rfl⟩ := lift_map hk σ hσ
    rw [adjust_triangle,hv _ hσ]
    have h : pull b k = q := funext hb
    rw [← δ_pull,h,hq _ (subset_univ _),sub_zero]
  · intro σ hσ
    rw [adjust_triangle,δ_sub,hp σ hσ]
  · intro e he
    obtain ⟨v,rfl⟩ := lift_map (f := k.comp u) (hk.comp hu) e (he.trans hr.subset)
    rw [Pi.sub_apply,sub_eq_zero]
    change pull p (k.comp u) v = b (k.comp (u.comp v))
    rw [hb,← huq]
    rfl

end

end TwoLink.External.Thom
