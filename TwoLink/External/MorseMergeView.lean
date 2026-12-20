module

public import TwoLink.External.MorseSorting
public import TwoLink.External.MorseCancelData

/-!
# Viewing either end of a height as the lower end

The same body may be examined with its original or reflected
height. In both views, the closed intervals strictly inside (0,1)
have compact preimages. Changes supported in such intervals
translate back to changes of the original height.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse.Merge

open scoped Topology ContDiff Manifold
open Function Set Filter Manifold Morse.Sort

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

variable {B : FibreBody} {H : B.Height} {f g : B.X → ℝ} {x y : B.X}
  {V : Set B.X} {a b r : ℝ}

def View (H : B.Height) (f : B.X → ℝ) : Prop := f = H.f ∨ f = reflect H.f

namespace View

variable (h : View H f)
include h

lemma smooth : Smooth 3 f := by
  rcases h with rfl | rfl
  · exact H.smooth
  exact reflect_smooth H.smooth

lemma critical : Critical 3 f x ↔ Critical 3 H.f x := by
  rcases h with rfl | rfl
  · rfl
  exact reflect_critical H.smooth

lemma range (hx : x ∈ H.events) : f x ∈ Ioo 0 1 := by
  have h₁ := H.pos x
  have h₂ := FibreBody.Height.event_lt hx
  rcases h with rfl | rfl
  · exact ⟨h₁,h₂⟩
  exact ⟨sub_pos.mpr h₂,sub_lt_self _ h₁⟩

lemma top (hx : x ∈ B.K) : f x ≤ 1 := by
  rcases h with rfl | rfl
  · exact (H.mem _).mp hx
  exact (sub_lt_self _ (H.pos _)).le

lemma wall (hx : x ∈ frontier B.K) : 1 ≤ f x ∨ f x ≤ 0 := by
  rcases h with rfl | rfl
  · exact Or.inl ((H.boundary x).mp hx).ge
  right
  rw [reflect,(H.boundary x).mp hx,sub_self]

lemma inside (hp : 0 ≤ f x) (hb : f x ≤ 1) : x ∈ B.K := by
  apply (H.mem _).mpr
  rcases h with rfl | rfl
  · exact hb
  exact sub_nonneg.mp hp

lemma band (ha : 0 < a) (hb : b < 1) : IsCompact (f ⁻¹' Icc a b) :=
  B.compact.of_isClosed_subset (isClosed_Icc.preimage h.smooth.continuous)
    (fun _ hz => h.inside (ha.le.trans hz.1) (hz.2.trans hb.le))

lemma distinct : InjOn f H.events := by
  rcases h with rfl | rfl
  · exact H.distinct
  exact fun _ hx _ hy he => H.distinct hx hy (sub_right_injective he)

lemma normal (hx : x ∈ H.events) : Nonempty (Normal 3 f x) := by
  rcases h with rfl | rfl
  · exact H.normal hx
  obtain ⟨N⟩ := H.normal hx
  obtain ⟨N',_⟩ := N.reflected
  exact ⟨N'⟩

lemma isolate (ha : Adjacent H.events f x y) :
    ∃ p, 0 < p ∧ 0 < f x-p ∧ f y+p < 1 ∧
      ∀ z, f z ∈ Icc (f x-p) (f y+p) → Critical 3 f z → z = x ∨ z = y := by
  obtain ⟨p,hp,hx,hy,hi⟩ := ha.buffer H.finite h.distinct (h.range ha.1).1 (h.range ha.2.1).2
  exact ⟨p,hp,hx,hy,fun z hz hc => hi _ ⟨h.inside (hx.le.trans hz.1) (hz.2.trans hy.le),
    h.critical.mp hc⟩ hz⟩

lemma change (R : Revalue 3 f g y r) (ha : 0 < a)
    (he : ∀ z, f z ≤ a → g z = f z)
    (hn : ∀ z ∈ H.events, z ≠ y → f z ≠ r) :
    ∃ G : B.Height, View G g ∧ G.events = H.events := by
  rcases h with rfl | rfl
  · exact ⟨H.retune R hn,Or.inl rfl,R.locus _⟩
  have R' : Revalue 3 H.f (reflect g) y (1-r) :=
    Revalue.unreflect H.smooth (by rw [sub_sub_cancel];exact R) ha he
  have hn' (z : B.X) (hz : z ∈ H.events) (h : z ≠ y) : H.f z ≠ 1-r := by
    intro he'
    apply hn z hz h
    rw [reflect,he',sub_sub_cancel]
  refine ⟨H.retune R' hn',Or.inr ?_,R'.locus _⟩
  change g = reflect (reflect g)
  ext z
  rw [reflect,reflect,sub_sub_cancel]

lemma remove (R : Replacement f a b) (ha : 0 < a) (hb : b < 1)
    (hx : f x ∈ Icc a b) (hy : f y ∈ Icc a b)
    (hu : ∀ z, f z ∈ Icc a b → Critical 3 f z → z = x ∨ z = y) :
    ∃ G : B.Height, G.events = H.events \ {x,y} := by
  rcases h with rfl | rfl
  · exact (H.remove_pair R ha hb hx hy hu).imp fun _ h => h.1
  exact (H.remove_pair R.unreflect (sub_pos.mpr hb) (sub_lt_self _ ha)
    (Replacement.mirror_mem.mp hx) (Replacement.mirror_mem.mp hy)
    (fun z hz hc => hu _ (Replacement.mirror_mem.mpr hz)
      ((reflect_critical H.smooth).mpr hc))).imp fun _ h => h.1

end View

end TwoLink.External.Morse.Merge
