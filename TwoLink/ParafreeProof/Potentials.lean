module

public import TwoLink.ParafreeProof.Cocycles
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Prescribing gradients in p-covers

A permutation-module version of Tursunbaev–Ignatev, Lemma 3.1.
Allowing an extra infinite cyclic coordinate follows by compactness of
the finite alphabet. No division ring occurs in these statements.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Algebra

open Filter

variable {G W X A : Type} [Group G] [Group W] {p : ℕ}

theorem ResiduallyP.separate [Fact p.Prime] (h : ResiduallyP p G)
    (z : G) (s : Finset G) : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
      IsPGroup p Q ∧ ∃ q : G →* Q, ∀ g ∈ s, q g = q z → g = z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ModChar p, inferInstance, inferInstance, pgroup_modChar p, 1, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨Q,_,_,hQ,q,hq⟩ := ih
    by_cases hz : g = z
    · exact ⟨Q,inferInstance,inferInstance,hQ,q,by
        intro x hx he
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hz
        · exact hq _ hx he⟩
    obtain ⟨R,_,_,hR,r,hr⟩ := h (g/z) (mt div_eq_one.mp hz)
    refine ⟨Q × R,inferInstance,inferInstance,pgroup_prod hQ hR,q.prod r,?_⟩
    intro x hx he
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact (hr ((map_div r _ _).trans (div_eq_one.mpr (congrArg Prod.snd he)))).elim
    · exact hq _ hx (congrArg Prod.fst he)

namespace Gradient

def delta [AddCommGroup A] (f : W → A) (w a : W) := f (w*a) - f w

lemma delta_eq_zero [AddCommGroup A] {f : W → A} {w a : W} :
    delta f w a = 0 ↔ f (w*a) = f w := sub_eq_zero

open scoped Classical in
def spike {X W : Type} (p : ℕ) (z : W) (i : X) (w : W) (j : X) : ZMod p :=
  if w = z ∧ j = i then 1 else 0

/-- Realize all x-increments and keep every other increment constant along
the fibres of q. Evaluate a crossed homomorphism at the identity. -/
theorem finite_lift [Fact p.Prime] {x : X → W} (cmp : PComparison p (FreeGroup.lift x))
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (q : W →* Q)
    (a : Q → X → ZMod p) :
    ∃ f : W → ZMod p, (∀ w i, delta f w (x i) = a (q w) i) ∧
      ∀ u v : W, q u = q v → ∀ b, delta f u b = delta f v b := by
  obtain ⟨d,⟨hx,hd⟩,_⟩ :=
    lemma_3_1 cmp hQ q (Cocycle.regular p Q) (fun i r => a r i)
  let f (w : W) := d w 1
  have de (w b : W) : delta f w b = d b (q w) := by
    simp only [delta,f,hd,Pi.add_apply,Cocycle.regular,MonoidHom.coe_mk,OneHom.coe_mk,
      LinearMap.funLeft_apply,one_mul,add_sub_cancel_left]
  refine ⟨f,fun w i => ?_,fun u v h b => by rw [de,de,h]⟩
  rw [de,hx]

omit [Group W] in
/-- One ultrafilter suffices for all coordinates of the function. -/
theorem finite_limit {I : Type} [Finite A] (f : Finset I → W → A) :
    ∃ g : W → A, ∀ (w : W), ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset I)) : Filter (Finset I)),
      f s w = g w := by
  have hw (w : W) : ∃ a, ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset I)) : Filter (Finset I)),
      f s w = a :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (fun _ => ⟨_,rfl⟩))
  exact Classical.axiomOfChoice hw

lemma in_test {I : Type} (i : I) :
    ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset I)) : Filter (Finset I)), i ∈ s := by
  classical
  exact ((eventually_ge_atTop ({i} : Finset I)).filter_mono (Ultrafilter.of_le _)).mono
    fun _ hs => hs (Finset.mem_singleton_self _)

lemma delta_limit [AddCommGroup A] {I : Type} (l : Filter I) {f : I → W → A} {g : W → A}
    (h : ∀ w, ∀ᶠ s in l, f s w = g w) (w a : W) :
    ∀ᶠ s in l, delta (f s) w a = delta g w a :=
  ((h (w*a)).and (h w)).mono fun _ e => congrArg₂ (· - ·) e.1 e.2

variable [Fact p.Prime]

/-- Lift a single spike over Q × ℤ, preserving all fibre equalities. -/
theorem cylinder_lift {x : X → W} (cmp : PComparison p (FreeGroup.lift x))
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (q : W →* Q)
    (χ : W →* Multiplicative ℤ) (z : W) (i : X) :
    ∃ f : W → ZMod p,
      (∀ w j, delta f w (x j) = spike p (q z,χ z) i (q w,χ w) j) ∧
      ∀ u v : W, q u = q v → χ u = χ v → ∀ b, delta f u b = delta f v b := by
  classical
  have localLift (s : Finset (Multiplicative ℤ)) : ∃ f : W → ZMod p,
      (∀ w, χ w ∈ s → ∀ j, delta f w (x j) = spike p (q z,χ z) i (q w,χ w) j) ∧
      ∀ u v : W, q u = q v → χ u = χ v → ∀ b, delta f u b = delta f v b := by
    obtain ⟨R,_,_,hR,r,hr⟩ := (integer_residuallyP p).separate (χ z) s
    obtain ⟨f,hx,hy⟩ := finite_lift cmp (pgroup_prod hQ hR) (q.prod (r.comp χ))
      (spike p (q z,r (χ z)) i)
    refine ⟨f,fun w hw j => ?_,fun u v hu hv => hy _ _ (Prod.ext hu (congrArg r hv))⟩
    have e : r (χ w) = r (χ z) ↔ χ w = χ z := ⟨hr _ hw,congrArg r⟩
    rw [hx]
    simp only [spike,MonoidHom.prod_apply,MonoidHom.comp_apply,Prod.mk.injEq,e]
  choose f hx hy using localLift
  obtain ⟨g,hg⟩ := finite_limit f
  have dg := delta_limit _ hg
  refine ⟨g,fun w j => ?_,fun u v he hc b => ?_⟩
  · obtain ⟨s,hs,hs'⟩ := ((in_test (χ w)).and (dg w (x j))).exists
    exact hs'.symm.trans (hx _ w hs j)
  · obtain ⟨s,hs,hs'⟩ := ((dg u b).and (dg v b)).exists
    exact hs.symm.trans ((hy s u v he hc b).trans hs')

end Gradient
end TwoLink.Algebra
