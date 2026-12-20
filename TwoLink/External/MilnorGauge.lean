module

public import TwoLink.External.MilnorInterleave

/-!
# Classifying maps related by a change of labels

Equality of the holonomies at one point gives a change of labels on
every point of a path connected source. Consequently the restriction of
a classifying map to a product with a simply connected factor can be
deformed to a classifying map on the other factor alone.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor

open Set Filter Topology
open scoped unitInterval Classical

variable {X A B P : Type} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace B] [Group P]

def fiber (a : A) : C(B,A × B) := ⟨fun b => (a,b),by fun_prop⟩

lemma freeze [SimplyConnectedSpace A] (a : A) (b : B) (p : Path (a,b) (a,b)) :
    p.Homotopic ((p.map continuous_snd).map (fiber a).continuous) := by
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (Path.refl a)
  refine ⟨{
    toFun t := (F t,(p t.2).2)
    continuous_toFun := F.continuous.prodMk (p.continuous.comp continuous_snd).snd
    map_zero_left t := Prod.ext (F.toHomotopy.apply_zero t) rfl
    map_one_left t := Prod.ext (F.toHomotopy.apply_one t) rfl
    prop' t s h := Prod.ext (F.eq_fst t h) rfl }⟩

namespace Rows

variable {T S : VK.Transport X P}

def adjust (R : Rows S) (l : X → P)
    (hl : ∀ {x y} (p : Path x y), l y * S.val p = T.val p * l x) : Rows T where
  w := R.w
  label n x := l x * R.label n x
  cover := R.cover
  parallel := by
    intro n x y p hp
    rw [R.parallel n p hp,← mul_assoc,hl p,mul_assoc]

lemma adjust_point (R : Rows S) (l : X → P)
    (hl : ∀ {x y} (p : Path x y), l y * S.val p = T.val p * l x) (x : X) :
    (R.adjust l hl).point x = l x • R.point x := by
  apply Subtype.ext
  funext n g
  rw [R.coord]
  rfl

theorem change_labels [PathConnectedSpace X] (x₀ : X)
    (h : ∀ p : Path x₀ x₀, T.val p = S.val p) :
    ∃ l : X → P, ∀ {x y} (p : Path x y), l y * S.val p = T.val p * l x := by
  let r := PathConnectedSpace.somePath x₀
  refine ⟨fun y => T.val (r y) * (S.val (r y))⁻¹,?_⟩
  intro x y p
  have H := h (((r x).trans p).trans (r y).symm)
  rw [T.trans,T.trans,S.trans,S.trans,T.symm,S.symm] at H
  calc
    _ = T.val (r y) * ((S.val (r y))⁻¹ * (S.val p * S.val (r x))) * (S.val (r x))⁻¹ := by group
    _ = _ := by rw [← H]; group

theorem homotopic_of_loops [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    {U : Rows T} {V : Rows S} (hu : U.Supported 0) (hv : V.Supported 1) (x : X)
    (h : ∀ p : Path x x, T.val p = S.val p) : U.classify.Homotopic V.classify := by
  obtain ⟨l,hl⟩ := change_labels x h
  have he : (V.adjust l hl).classify = V.classify := by
    ext y
    rw [classify_apply,adjust_point,proj_smul]
    rfl
  exact he ▸ U.homotopic (V.adjust l hl) hu hv

theorem split_factor [SimplyConnectedSpace A] [PathConnectedSpace B]
    [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]
    {R : Rows T} (hR : R.Supported 0) (f : C(A × B,X))
    (a : A) (D : Rows (T.pull (f.comp (fiber a)))) (hd : D.Supported 1) :
    (R.pull f).classify.Homotopic (D.classify.comp ContinuousMap.snd) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  apply homotopic_of_loops (hR.pull f) (hd.pull ContinuousMap.snd) (a,b)
  intro p
  have h := T.homotopic ((freeze a b p).map f)
  exact h

end Rows
end TwoLink.External.Milnor
