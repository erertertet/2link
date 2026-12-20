module

public import TwoLink.External.UncapChart

/-!
# The old region and the projection pole

Use an outgoing boundary point as the pole of projection. It misses
both the original disks and the entire closed incoming cap, including
the seam.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Uncap

open Set Topology Metric Function Filter Manifold Ambient CapEnds
open scoped ContDiff Manifold Classical

variable {V : Cobordism (Sphere 4)} (C : Capped V)

def retain (y : V.Y) : C.W := if h : y ∈ C.O then C.keep ⟨y,h⟩ else C.cap 0

lemma retain_eq {y : V.Y} (hy : y ∈ C.O) : retain C y = C.keep ⟨y,hy⟩ := by
  rw [retain,dite_eq_left hy]

lemma retain_inj : InjOn (retain C) V.region := by
  intro x hx y hy h
  rw [retain_eq C (C.region hx),retain_eq C (C.region hy)] at h
  exact congrArg Subtype.val (C.keepOpen.injective h)

lemma retain_join (u : Sphere 4) (r : ℝ) (hr : 0 < r) :
    retain C (V.incoming.c (u,1-r)) = C.cap (r⁻¹ • u.val) := by
  obtain ⟨h,e⟩ := C.join u (1-r) (sub_lt_self _ hr)
  rw [retain_eq C h,e,sub_sub_cancel]

lemma retain_strict {y : V.Y} (hy : y ∈ interior V.region) {z : E 5}
    (h : retain C y = C.cap z) : 1 < ‖z‖ := by
  rw [retain_eq C (C.region (interior_subset hy))] at h
  exact C.strict _ hy _ h

lemma retain_regular {y : V.Y} (hy : y ∈ V.region) :
    ContMDiffAt (𝓡 5) (𝓡 5) ∞ (retain C) y ∧
      IsDiffImmersionAt (𝓡 5) (𝓡 5) (retain C) y := by
  let j (x : V.Y) : C.O := if h : x ∈ C.O then ⟨x,h⟩ else ⟨y,C.region hy⟩
  have h (x : V.Y) (hx : x ∈ C.O) : j x = ⟨x,hx⟩ := by simp [j,hx]
  have he : Subtype.val ∘ j =ᶠ[𝓝 y] id := by
    filter_upwards [C.O.isOpen.mem_nhds (C.region hy)] with x hx
    rw [comp_apply,h x hx]
    rfl
  have hs : ContMDiffAt (𝓡 5) (𝓡 5) ∞ j y :=
    (ContMDiffAt.subtypeVal_comp_iff C.O _ _).mp
      ((contMDiffAt_id (I := 𝓡 5) (n := ∞) (x := y)).congr_of_eventuallyEq he)
  have hi : IsDiffImmersionAt (𝓡 5) (𝓡 5) j y := by
    apply IsDiffImmersionAt.of_comp (hs.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (n := ∞) _).mdifferentiableAt (by simp))
    have h' : IsDiffImmersionAt (𝓡 5) (𝓡 5) id y := by
      apply IsDiffImmersionAt.of_injective_of_finiteDimensional
      rw [mfderiv_id]
      exact injective_id
    exact h'.congr he
  have e : retain C =ᶠ[𝓝 y] C.keep ∘ j := by
    filter_upwards [C.O.isOpen.mem_nhds (C.region hy)] with x hx
    rw [comp_apply,h x hx,retain_eq C hx]
  exact ⟨((C.keepLocal (j y)).contMDiffAt.comp y hs).congr_of_eventuallyEq e,
    (((C.keepLocal (j y)).isDiffImmersionAt (by simp)).comp hi).congr e⟩

def pole (x : Sphere 4) := retain C (V.outgoing.c (x,0))

lemma pole_off_cap (x : Sphere 4) {z : E 5} (hz : ‖z‖ ≤ 1) : C.cap z ≠ pole C x := by
  have h := (V.outgoing.inside x 0).mpr le_rfl
  intro e
  have he := e.symm
  rw [pole,retain_eq C (C.region h)] at he
  have ht : ‖z‖ = 1 := hz.antisymm (C.outside _ h z he)
  let u : Sphere 4 := ⟨z,mem_sphere_zero_iff_norm.mpr ht⟩
  have hj : retain C (V.incoming.c (u,0)) = C.cap z := by
    simpa only [sub_self,inv_one,one_smul] using retain_join C u 1 zero_lt_one
  have hi := retain_inj C ((V.incoming.inside u 0).mpr le_rfl) h (hj.trans e)
  exact disjoint_left.mp V.separate (mem_range_self _) ⟨_,hi.symm⟩

variable {m : ℕ} {L : TwoLink m} (F : V.Filling (fromSphere L))

lemma pole_off_fill (x : Sphere 4) (i : Fin m) {y : E 3} (hy : y ∈ closedBall 0 1) :
    retain C (F.disk i y) ≠ pole C x := by
  intro he
  have h := (V.outgoing.inside x 0).mpr le_rfl
  have e := retain_inj C (F.into i hy) h he
  have hf : F.disk i y ∈ frontier V.region := by
    rw [V.boundary,e]
    exact Or.inr ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := F.boundary_point i hy hf
  exact disjoint_left.mp V.separate ⟨_,hu.symm⟩ ⟨_,e.symm⟩

end TwoLink.External.Uncap
