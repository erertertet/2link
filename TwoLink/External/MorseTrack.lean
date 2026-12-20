module

public import TwoLink.External.MorsePassageTwist
public import TwoLink.External.ProductChange

/-!
# Regular bands with a common parameter surface

The time is absolute height. A track may use arbitrary collars at
the ends. Its projections are smooth along any smooth family staying
inside the band, by local inversion and uniqueness on each level.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped Topology Manifold ContDiff
open Set Function Filter Topology Manifold NormalForm

structure Track (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    (f : X → ℝ) (S : Type) [TopologicalSpace S] [ChartedSpace (E n) S] (a b : ℝ) where
  go : S × ℝ → X
  localD : ∀ q, q.2 ∈ Icc a b → IsLocalDiffeomorphAt (timeModel n) (𝓡 (n+1)) ∞ go q
  value : ∀ q, q.2 ∈ Icc a b → ∀ᶠ p in 𝓝 q, f (go p) = p.2
  inj : ∀ t ∈ Icc a b, Injective (fun u => go (u,t))
  full : ∀ x, f x ∈ Icc a b → ∃ u, go (u,f x) = x

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    {S : Type} [TopologicalSpace S] [ChartedSpace (E n) S]
    {a b c d t : ℝ} {f : X → ℝ}

namespace Track

variable (G : Track n f S a b)

def restrict (hs : Icc c d ⊆ Icc a b) : Track n f S c d where
  go := G.go
  localD q h := G.localD q (hs h)
  value q h := G.value q (hs h)
  inj t h := G.inj t (hs h)
  full x h := G.full x (hs h)

lemma height (u : S) (ht : t ∈ Icc a b) : f (G.go (u,t)) = t :=
  (G.value _ ht).self_of_nhds

def read (u : S) (x : X) : S := if h : f x ∈ Icc a b then (G.full x h).choose else u

lemma read_at (u : S) {x : X} (hx : f x ∈ Icc a b) : G.go (G.read u x,f x) = x := by
  rw [read,dite_eq_left hx]
  exact (G.full x hx).choose_spec

lemma read_go (u v : S) (ht : t ∈ Icc a b) : G.read u (G.go (v,t)) = v := by
  have h := G.read_at u (show f (G.go (v,t)) ∈ Icc a b by rwa [G.height v ht])
  rw [G.height v ht] at h
  exact G.inj _ ht h

lemma read_smooth {A K M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace K] {I : ModelWithCorners ℝ A K} [TopologicalSpace M]
    [ChartedSpace K M] (u : S) {p : M → X} {x : M}
    (hp : ContMDiffAt I (𝓡 (n+1)) ∞ p x)
    (hm : ∀ᶠ y in 𝓝 x, f (p y) ∈ Icc a b) :
    ContMDiffAt I (𝓡 n) ∞ (G.read u ∘ p) x := by
  have hx := hm.self_of_nhds
  let q := (G.read u (p x),f (p x))
  have he : G.go q = p x := G.read_at _ hx
  have h := G.localD q hx
  have hg : ContMDiffAt (𝓡 (n+1)) (timeModel n) ∞ h.localInverse (p x) :=
    he ▸ h.contMDiffAt_localInverse
  have ht : Tendsto h.localInverse (𝓝 (p x)) (𝓝 q) := he ▸ (Change.of_local h).symm.tends
  have hr : ∀ᶠ w in 𝓝 (p x), G.go (h.localInverse w) = w := he ▸ h.localInverse_eventuallyEq_right
  apply (hg.fst.comp x hp).congr_of_eventuallyEq
  filter_upwards [hm,hp.continuousAt.eventually hr,
    hp.continuousAt.eventually (ht.eventually (G.value q hx))] with y hy he' ht'
  rw [he'] at ht'
  apply G.inj _ hy
  change G.go (G.read u (p y),f (p y)) = G.go ((h.localInverse (p y)).1,f (p y))
  rw [G.read_at _ hy,ht',Prod.mk.eta,he']

variable (Y : Level n f t)

def atLevel (ht : t ∈ Icc a b) (u : S) : Y.Space := Y.point _ (G.height u ht)

variable (ht : t ∈ Icc a b)

lemma at_incl (u : S) : Y.incl (G.atLevel Y ht u) = G.go (u,t) := rfl

lemma at_bijective : Bijective (G.atLevel Y ht) := by
  refine ⟨fun u v h => G.inj _ ht (congrArg Y.incl h),fun y => ?_⟩
  obtain ⟨u,hu⟩ := G.full (Y.incl y) (by rwa [Y.height])
  rw [Y.height] at hu
  exact ⟨u,Y.injective hu⟩

variable [IsManifold (𝓡 (n+1)) ∞ X]

def face (G : Track n f S a b) (Y : Level n f t) (ht : t ∈ Icc a b) : S ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ Y.Space where
  toEquiv := Equiv.ofBijective _ (G.at_bijective Y ht)
  contMDiff_toFun u := by
    apply Y.lift_smooth
    change ContMDiffAt (𝓡 n) (𝓡 (n+1)) ∞ (G.go ∘ fun z => (z,t)) u
    exact (G.localD (u,t) ht).contMDiffAt.comp u (contMDiffAt_id.prodMk contMDiffAt_const)
  contMDiff_invFun := by
    let e := Equiv.ofBijective _ (G.at_bijective Y ht)
    intro y
    have h : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (G.read (e.symm y) ∘ Y.incl) y :=
      G.read_smooth _ (Y.incl_smooth _) (Eventually.of_forall fun _ => by rwa [Y.height])
    apply h.congr_of_eventuallyEq
    filter_upwards with z
    change e.symm z = G.read (e.symm y) (Y.incl z)
    apply e.injective
    rw [e.apply_symm_apply]
    apply Y.injective
    exact (show G.go (G.read (e.symm y) (Y.incl z),t) = Y.incl z by
      have h' := G.read_at (e.symm y) (show f (Y.incl z) ∈ Icc a b by rwa [Y.height])
      rwa [Y.height] at h').symm

lemma face_incl (u : S) : Y.incl (G.face Y ht u) = G.go (u,t) := rfl

lemma face_back (u : S) (y : Y.Space) :
    (G.face Y ht).symm y = G.read u (Y.incl y) := by
  obtain ⟨x,rfl⟩ := (G.face Y ht).surjective y
  exact ((G.face Y ht).symm_apply_apply x).trans (G.read_go u x ht).symm

end Track

variable [IsManifold (𝓡 (n+1)) ∞ X] {A : Level n f a} {B : Level n f b}
  {L : EndShift (n+1) f a} {R : EndShift (n+1) f b}

namespace Passage

variable (P : Passage A B L R)

lemma go_local (q : A.Space × ℝ) (hq : q.2 ∈ Icc a b) :
    IsLocalDiffeomorphAt (timeModel n) (𝓡 (n+1)) ∞ P.go q := by
  let v (x : X) := (P.read q.1 x,f x)
  have hm : f (P.go q) ∈ Icc a b := by rw [P.go_height _ hq];exact hq
  refine Change.local_diffeo (g := v) (q := P.go q) ⟨rfl,?_,?_,?_,?_⟩
  · exact (P.forward _ _ hq).mono fun _ h => h.1
  · filter_upwards [(P.reverse _ hm).eventually_nhds] with y hy
    refine ContMDiffAt.prodMk (A.lift_smooth ?_) (A.smooth y)
    apply hy.self_of_nhds.1.congr_of_eventuallyEq
    filter_upwards [hy] with z hz
    obtain ⟨u,hu,_⟩ := hz.2
    exact (congrArg A.incl (P.read_eq q.1 hu)).trans hu.symm
  · filter_upwards [P.forward _ _ hq] with z hz
    exact Prod.ext (P.read_eq q.1 hz.2.2) hz.2.1
  exact (P.read_near q.1 hm).mono fun _ h => h.2

def track : Track n f A.Space a b where
  go := P.go
  localD := P.go_local
  value q h := (P.forward _ _ h).mono fun _ hc => hc.2.1
  inj t ht u v he := A.injective <|
    (P.back_go u ht).symm.trans ((congrArg P.back he).trans (P.back_go v ht))
  full _ h := by
    obtain ⟨u,_,hu⟩ := P.coordinates h
    exact ⟨u,hu⟩

lemma track_low (u : A.Space) : P.track.face A (left_mem_Icc.mpr P.ab.le) u = u :=
  A.injective (P.start_eq u)

lemma track_high (u : A.Space) : P.track.face B (right_mem_Icc.mpr P.ab.le) u = P.e u :=
  B.injective (P.finish_eq u)

end Passage

end TwoLink.External.Morse
