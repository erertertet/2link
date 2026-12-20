module

public import TwoLink.External.Sphere

/-!
# Cochains close to the diagonal

All cochains here are functions of vertices. Equations hold on tuples
lying in a sufficiently small neighborhood of each point. This lets us
glue across two open sets without defining a cochain complex of spaces.
For the application to link groups we only need degree two on the
ambient sphere and degree one on the overlap of its two charts.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.LocalCochain

open Set Filter Topology
open scoped Classical unitInterval

variable {X B : Type} [TopologicalSpace X] [AddCommGroup B]

/-- Alternating coboundary on edges. -/
def δ (b : X → X → B) (x y z : X) : B := b x y + b y z - b x z

/-- A primitive on an open set means equality on a neighborhood of
each point. All cochains are extended arbitrarily away from this set. -/
def Primitive (s : Set X) (c : X → X → X → B) (b : X → X → B) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ y ∈ U, ∀ z ∈ U, δ b a y z = c a y z

/-- The tetrahedron equation on one patch. -/
def Tetra (U : Set X) (c : X → X → X → B) : Prop :=
  ∀ w ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, c w x y + c w y z = c x y z + c w x z

def Closed (s : Set X) (c : X → X → X → B) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝 x, Tetra U c

def Exact (s : Set X) (c : X → X → X → B) : Prop :=
  ∃ b, Primitive s c b

def Vanishes (X B : Type) [TopologicalSpace X] [AddCommGroup B] : Prop :=
  ∀ c : X → X → X → B, Closed univ c → Exact univ c

/-- A local primitive for a one-cocycle can be chosen globally. -/
def One (s : Set X) (B : Type) [AddCommGroup B] : Prop :=
  ∀ d : X → X → B, Primitive s 0 d →
    ∃ f : X → B, ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, d a b = f b - f a

variable {s t : Set X} {c : X → X → X → B} {b d : X → X → B}

section
omit [TopologicalSpace X]

lemma δ_sub (b d : X → X → B) (x y z : X) :
    δ (b - d) x y z = δ b x y z - δ d x y z := by
  simp only [δ,Pi.sub_apply]
  abel

lemma tetra_δ (s : Set X) (b : X → X → B) : Tetra s (δ b) := by
  intro w _ x _ y _ z _
  unfold δ
  abel

lemma Tetra.sub {k : X → X → X → B} (hc : Tetra s c) (hk : Tetra s k) :
    Tetra s (c - k) := by
  intro w hw x hx y hy z hz
  simp only [Pi.sub_apply]
  rw [sub_add_sub_comm, hc w hw x hx y hy z hz, hk w hw x hx y hy z hz, sub_add_sub_comm]

lemma Tetra.mono (hc : Tetra s c) (ht : t ⊆ s) : Tetra t c :=
  fun w hw x hx y hy z hz => hc w (ht hw) x (ht hx) y (ht hy) z (ht hz)

end

lemma Primitive.sub (hb : Primitive s c b) (hd : Primitive t c d) :
    Primitive (s ∩ t) 0 (b - d) := by
  intro x hx
  obtain ⟨U,hU,h⟩ := hb x hx.1
  obtain ⟨V,hV,k⟩ := hd x hx.2
  refine ⟨U ∩ V, inter_mem hU hV, fun a ha y hy z hz => ?_⟩
  rw [δ_sub,h a ha.1 y hy.1 z hz.1,k a ha.2 y hy.2 z hz.2,sub_self]
  rfl

lemma Primitive.change (hb : Primitive s c b) (f : X → B) :
    Primitive s c (fun a y => b a y - (f y - f a)) := by
  intro x hx
  obtain ⟨U,hU,h⟩ := hb x hx
  refine ⟨U,hU,fun a ha y hy z hz => ?_⟩
  rw [← h a ha y hy z hz]
  simp only [δ, sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

/-- An open two-set cover admits a selector locally forced to each
side away from the overlap. -/
lemma selector [NormalSpace X] (hs : IsOpen s) (ht : IsOpen t)
    (cover : ∀ x, x ∈ s ∨ x ∈ t) :
    ∃ W : Set X, (∀ x, x ∉ t → W ∈ 𝓝 x) ∧ (∀ x, x ∉ s → Wᶜ ∈ 𝓝 x) := by
  obtain ⟨W,hW,h,h'⟩ := normal_exists_closure_subset ht.isClosed_compl hs
    (fun x hx => (cover x).resolve_right hx)
  exact ⟨W,fun x hx => hW.mem_nhds (h hx),fun x hx => mem_of_superset
    (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure W)ᶜ from
      fun he => hx (h' he))) (compl_subset_compl.mpr subset_closure)⟩

theorem glue [NormalSpace X] (hs : IsOpen s) (ht : IsOpen t)
    (cover : ∀ x, x ∈ s ∨ x ∈ t) (left : Exact s c) (right : Exact t c)
    (overlap : One (s ∩ t) B) : Exact univ c := by
  obtain ⟨b,hb⟩ := left
  obtain ⟨d,hd⟩ := right
  obtain ⟨f,hf⟩ := overlap _ (hb.sub hd)
  obtain ⟨W,hW,hVc⟩ := selector hs ht cover
  let b' : X → X → B := fun x y => b x y - (f y - f x)
  let k : X → X → B := fun x => if x ∈ W then b' x else d x
  refine ⟨k,fun p _ => ?_⟩
  by_cases hp : p ∈ s
  · obtain ⟨U,hU,h⟩ := hb.change f p hp
    have e : ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ y ∈ V, k a y = b' a y := by
      by_cases hq : p ∈ t
      · obtain ⟨V,hV,eq⟩ := hf p ⟨hp,hq⟩
        refine ⟨V,hV,fun a ha y hy => ?_⟩
        have e : b a y - d a y = f y - f a := eq a ha y hy
        unfold k
        split
        · rfl
        · unfold b'
          rw [← e,sub_sub_cancel]
      exact ⟨W,hW p hq,fun a ha y _ => by simp only [k,ite_eq_left ha]⟩
    obtain ⟨V,hV,eq⟩ := e
    refine ⟨U ∩ V,inter_mem hU hV,fun a ha y hy z hz => ?_⟩
    rw [δ,eq a ha.2 y hy.2,eq y hy.2 z hz.2,eq a ha.2 z hz.2]
    exact h a ha.1 y hy.1 z hz.1
  obtain ⟨V,hV,h⟩ := hd p ((cover p).resolve_left hp)
  refine ⟨V ∩ Wᶜ,inter_mem hV (hVc p hp),?_⟩
  intro a ha y hy z hz
  rw [← h a ha.1 y hy.1 z hz.1]
  simp only [δ,k,ite_eq_right ha.2,ite_eq_right hy.2]

end TwoLink.External.LocalCochain
