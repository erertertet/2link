module

public import TwoLink.External.MilnorMeridian

/-!
# Open covers for modifying a map in the tubes

The outside of a closed family of tubes, together with the individual
open coordinate charts, covers the sphere. The same holds in the
complement and after crossing with an interval.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Topology
open scoped unitInterval

variable {A B X Z ι : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Z]

theorem pasteFamily {W : ι → Type} [∀ i, TopologicalSpace (W i)]
    (u : A → X) (v : ∀ i, W i → X) (hu : IsOpenEmbedding u)
    (hv : ∀ i, IsOpenEmbedding (v i))
    (hd : ∀ i j b c, v i b = v j c → i = j)
    (hc : ∀ x, x ∈ range u ∨ ∃ i, x ∈ range (v i))
    (f : C(A,Z)) (g : ∀ i, C(W i,Z)) (h : ∀ a i b, u a = v i b → f a = g i b) :
    ∃ F : C(X,Z), (∀ a, F (u a) = f a) ∧ ∀ i b, F (v i b) = g i b := by
  have H (x : X) : ∃ z, (∀ a, x = u a → z = f a) ∧ ∀ i b, x = v i b → z = g i b := by
    rcases hc x with ⟨a,rfl⟩ | ⟨i,b,rfl⟩
    · exact ⟨f a,fun c he => congrArg f (hu.injective he),h a⟩
    refine ⟨g i b,fun a he => (h a i b he.symm).symm,?_⟩
    intro j c he
    obtain rfl := hd i j b c he
    exact congrArg (g i) ((hv i).injective he)
  choose F hF using H
  have h₀ : F ∘ u = f := funext fun a => (hF _).1 a rfl
  have h₁ (i) : F ∘ v i = g i := funext fun b => (hF _).2 i b rfl
  refine ⟨⟨F,continuous_iff_continuousAt.mpr ?_⟩,congrFun h₀,fun i => congrFun (h₁ i)⟩
  intro x
  rcases hc x with ⟨a,rfl⟩ | ⟨i,b,rfl⟩
  · rw [← hu.continuousAt_iff,h₀]
    exact f.continuous.continuousAt
  rw [← (hv i).continuousAt_iff,h₁]
  exact (g i).continuous.continuousAt

theorem paste (u : A → X) (v : ι → B → X) (hu : IsOpenEmbedding u)
    (hv : ∀ i, IsOpenEmbedding (v i))
    (hd : ∀ i j b c, v i b = v j c → i = j)
    (hc : ∀ x, x ∈ range u ∨ ∃ i, x ∈ range (v i))
    (f : C(A,Z)) (g : ι → C(B,Z)) (h : ∀ a i b, u a = v i b → f a = g i b) :
    ∃ F : C(X,Z), (∀ a, F (u a) = f a) ∧ ∀ i b, F (v i b) = g i b :=
  pasteFamily (W := fun _ => B) u v hu hv hd hc f g h

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L)

def outside (r : ℝ) : Set (Sphere 4) := (T.chart '' (univ ×ˢ closedBall (0:E 2) r))ᶜ

lemma open_outside (r : ℝ) : IsOpen (outside T r) :=
  ((isCompact_univ.prod (isCompact_closedBall _ _)).image T.cont).isClosed.isOpen_compl

lemma out_off {r : ℝ} (hr : 0 ≤ r) {x : Sphere 4} (hx : x ∈ outside T r) : x ∈ L.carrierᶜ := by
  intro h
  obtain ⟨i,y,rfl⟩ := mem_iUnion.mp h
  exact hx ⟨((i,y),0),⟨trivial,mem_closedBall_self hr⟩,T.zero i y⟩

lemma out_iff (r : ℝ) (i : Fin m) (b : ProductTube.Tube) :
    T.tubeMap i b ∈ outside T r ↔ r < ‖b.2‖ := by
  change T.chart ((i,b.1),b.2) ∉ T.chart '' _ ↔ _
  rw [T.inj.mem_set_image]
  simp

lemma disjoint (i j : Fin m) (b c : ProductTube.Tube) (h : T.tubeMap i b = T.tubeMap j c) :
    i = j := congrArg (fun z => z.1.1) (T.inj h)

lemma punctured_open (i : Fin m) : IsOpenEmbedding (punctured T i) :=
  IsOpenEmbedding.of_comp _ (isOpen_complement L).isOpenEmbedding_subtypeVal
    ((T.tubeOpen i).comp polar_open)

lemma punctured_cover (r : ℝ) (x : L.Complement) :
    x.val ∈ outside T r ∨ ∃ i, x ∈ range (punctured T i) := by
  by_cases h : x.val ∈ outside T r
  · exact .inl h
  obtain ⟨⟨⟨i,p⟩,z⟩,_,he⟩ := not_not.mp h
  have hz : z ≠ 0 := (T.off_link _ _).mp (he ▸ x.property)
  obtain ⟨q,hq⟩ := (polar_range (p,z)).mpr hz
  exact .inr ⟨i,q,Subtype.ext ((congrArg (T.tubeMap i) hq).trans he)⟩

abbrev Small := Sphere 2 × ↥(ball (0:E 2) 2)

def small (i : Fin m) : Small → Sphere 4 := fun p => T.tubeMap i (p.1,p.2.val)

lemma small_open (i : Fin m) : IsOpenEmbedding (small T i) :=
  (T.tubeOpen i).comp (IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)

lemma small_cover (x : Sphere 4) :
    x ∈ range (Subtype.val : outside T 1 → Sphere 4) ∨ ∃ i, x ∈ range (small T i) := by
  by_cases h : x ∈ outside T 1
  · exact .inl ⟨⟨x,h⟩,rfl⟩
  obtain ⟨⟨⟨i,p⟩,z⟩,hm,he⟩ := not_not.mp h
  exact .inr ⟨i,(p,⟨z,closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hm.2⟩),he⟩

end TwoLink.External.Meridian
