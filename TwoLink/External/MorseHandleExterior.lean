module

public import TwoLink.External.MorseHandleCross

/-!
# Comparing complements of the two handle cores

The exterior translation extends across the punctured tube by the polar
transition. Its ambient formula still applies on a neighborhood of every
point of the seam, which proves smoothness there.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Morse

open scoped ContDiff Topology Manifold
open Set Function Filter Manifold Topology SurgerySpace

variable {n p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
  {f : X → ℝ} {a b d : ℝ} {S : Set X}
  {A : Level n f a} {B : Level n f b}

structure ExteriorMap (F : Face (p+1) (q+1) A S d) (G : Face (q+1) (p+1) B S d) where
  map : X → X
  level : ∀ y ∈ S, f y = a → f (map y) = b
  side : ∀ y ∈ S, f y = a → map y ∈ S
  smooth : ∀ y ∈ S, f y = a → ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ map y
  match_flip : ∀ y ∈ frontier S, f y = a → ∀ᶠ z in 𝓝 y, ∀ u : Patch p q, u.2 ≠ 0 →
    A.incl (F.param u) = z → map z = B.incl (G.param (flip u))

namespace Face

variable [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X]
  (F : Face (p+1) (q+1) A S d)

lemma outside_old {x : A.Space} (hx : A.incl x ∈ S) : x ∈ F.tube.old := by
  rintro ⟨u,hu⟩
  subst x
  exact F.param_in (u,0) hx

lemma inverse_ne_zero (x : F.tube.old) (h : A.incl x.val ∉ S) :
    (F.inverse x.val).2 ≠ 0 := by
  apply F.tube.map_mem_old.mp
  change F.param (F.inverse x.val) ∈ F.tube.old
  rw [F.param_inverse h]
  exact x.property

end Face

namespace ExteriorMap

variable [T2Space X] [IsManifold (𝓡 (n+1)) ∞ X]
  {F : Face (p+1) (q+1) A S d} {G : Face (q+1) (p+1) B S d} (M : ExteriorMap F G)

open Classical in
def across (x : F.tube.old) : G.tube.old :=
  if h : A.incl x.val ∈ S then
    ⟨B.point (M.map (A.incl x.val)) (M.level _ h (A.height _)),
      G.outside_old (M.side _ h (A.height _))⟩
  else ⟨G.param (flip (F.inverse x.val)),
    G.tube.map_mem_old.mpr (flip_nonzero (F.inverse_ne_zero x h))⟩

lemma across_out {x : F.tube.old} (h : A.incl x.val ∈ S) :
    B.incl (M.across x).val = M.map (A.incl x.val) := by simp [across,h]

lemma across_in {x : F.tube.old} (h : A.incl x.val ∉ S) :
    (M.across x).val = G.param (flip (F.inverse x.val)) := by simp [across,h]

lemma across_param (u : Patch p q) (hu : F.param u ∈ F.tube.old) :
    (M.across ⟨F.param u,hu⟩).val = G.param (flip u) := by
  rw [M.across_in (F.param_in u),F.inverse_param]

lemma across_out_germ {x : F.tube.old} (h : A.incl x.val ∈ S) :
    ∀ᶠ z in 𝓝 x, B.incl (M.across z).val = M.map (A.incl z.val) := by
  have ht : ContinuousAt (fun z : F.tube.old => A.incl z.val) x :=
    A.continuous.continuousAt.comp continuous_subtypeVal.continuousAt
  by_cases hi : A.incl x.val ∈ interior S
  · exact (ht.eventually (isOpen_interior.eventually_mem hi)).mono
      fun z hz => M.across_out (interior_subset hz)
  have hm := M.match_flip (A.incl x.val) ⟨subset_closure h,hi⟩ (A.height _)
  filter_upwards [ht.eventually hm] with z hz
  by_cases hs : A.incl z.val ∈ S
  · exact M.across_out hs
  rw [M.across_in hs]
  exact (hz _ (F.inverse_ne_zero z hs) (congrArg A.incl (F.param_inverse hs))).symm

theorem across_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ M.across := by
  intro x
  apply (ContMDiffAt.subtypeVal_comp_iff G.tube.old _ _).mp
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun z : F.tube.old => z.val) x := contMDiff_subtypeVal _
  by_cases h : A.incl x.val ∈ S
  · apply B.lift_smooth
    exact ((M.smooth _ h (A.height _)).comp x
      ((A.incl_smooth _).comp x hs)).congr_of_eventuallyEq (M.across_out_germ h)
  have hu := (F.inverse_smooth h).comp x hs
  refine ((G.param_smooth _).comp x ((flip_smooth (F.inverse_ne_zero x h)).comp x hu)).congr_of_eventuallyEq ?_
  filter_upwards [(F.closed.isOpen_compl.preimage
    (A.continuous.comp continuous_subtypeVal)).eventually_mem h] with z hz
  exact M.across_in hz

lemma leftInverse (N : ExteriorMap G F)
    (he : ∀ y ∈ S, f y = a → N.map (M.map y) = y) : LeftInverse N.across M.across := by
  intro x
  apply Subtype.ext
  by_cases h : A.incl x.val ∈ S
  · have h' : B.incl (M.across x).val ∈ S := by
      rw [M.across_out h]
      exact M.side _ h (A.height _)
    apply A.injective
    rw [N.across_out h',M.across_out h,he _ h (A.height _)]
  have h' : B.incl (M.across x).val ∉ S := by
    rw [M.across_in h]
    exact G.param_in _
  rw [N.across_in h',M.across_in h,G.inverse_param,flip_flip (F.inverse_ne_zero x h),
    F.param_inverse h]

def equiv (N : ExteriorMap G F)
    (hl : ∀ y ∈ S, f y = a → N.map (M.map y) = y)
    (hr : ∀ y ∈ S, f y = b → M.map (N.map y) = y) :
    F.tube.old ≃ₘ⟮𝓡 n,𝓡 n⟯ G.tube.old :=
  ⟨⟨M.across,N.across,M.leftInverse N hl,N.leftInverse M hr⟩,M.across_smooth,N.across_smooth⟩

end ExteriorMap

end TwoLink.External.Morse
