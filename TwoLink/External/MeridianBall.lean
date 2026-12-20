module

public import TwoLink.External.MeridianSphere
public import TwoLink.External.MeridianGroup
public import TwoLink.External.HigherHurDisk

/-!
# Extending the meridional map with an exact radial collar

Precompose the extension by radial compression, so the map on the
outer half of Euclidean space is exactly the prescribed boundary map.
On any resulting exterior, a map to the punctured target induces a
marking extending the prime projection, with base points accounted for.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Topology SurgerySpace MeridianAttach TwoLink.Algebra

def compress : C(E 5,HigherHur.Ball 5) := by
  let r (z : E 5) := max ‖z‖ (1/2:ℝ)
  have hr (z) : 0 < r z := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)
  have h (z : E 5) : (r z)⁻¹ • z ∈ closedBall (0:E 5) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr z)),
      inv_mul_le_iff₀ (hr z),mul_one]
    exact le_max_left _ _
  have hc : Continuous r := continuous_norm.sup continuous_const
  exact ⟨_,((hc.inv₀ fun z => (hr z).ne').smul continuous_id).subtype_mk h⟩

lemma compress_outer {z : E 5} (hz : 1/2 ≤ ‖z‖) :
    compress z = HigherHur.rim (unit z) := by
  apply Subtype.ext
  change (max ‖z‖ (1/2:ℝ))⁻¹ • z = (unit z : E 5)
  rw [max_eq_left hz,unit_val (norm_pos_iff.mp (by linarith))]

namespace Classifier

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}
  {D : Classifier T x}

lemma simple (D : Classifier T x) : SimplyConnectedSpace (Y D.a) :=
  MeridianAttach.simple D.a (D.c x) D.ν D.loops D.normal

namespace Boundary

variable (F : D.Boundary)

structure Extension where
  f : C(E 5,Y D.a)
  outer : ∀ z, 1/2 ≤ ‖z‖ → f z = F.f (unit z)

theorem extend [Subsingleton (Ambient.H₂ (Y D.a))]
    [Subsingleton (Ambient.H 3 (Y D.a))] [Subsingleton (Ambient.H 4 (Y D.a))] :
    Nonempty F.Extension := by
  have := D.simple
  obtain ⟨g,hg⟩ := HigherHur.extend_four F.f
  exact ⟨⟨g.comp compress,fun z hz => (congrArg g (compress_outer hz)).trans (hg _)⟩⟩

lemma Extension.ray {F : D.Boundary} (G : F.Extension) (y : Sphere 4)
    {r : ℝ} (hr : 1/2 ≤ r) : G.f (r • y.val) = F.f y := by
  have hp : 0 < r := by linarith
  have he : ‖r • y.val‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_eq_of_mem_sphere y,mul_one]
  rw [G.outer _ (hr.trans_eq he.symm),unit_smul y hp]

lemma Extension.on_tube {F : D.Boundary} (G : F.Extension) (i : Fin m) (p : Sphere 2)
    {z : E 2} (hz : ‖z‖ < 2) {r : ℝ} (hr : 1/2 ≤ r) :
    G.f (r • (T.tubeMap i (p,z)).val) = disk D.a i z := by
  rw [G.ray _ hr,F.tube i p z hz]

theorem marking {Z : Type} [TopologicalSpace Z] (j : C(L.Complement,Z)) (k : C(Z,Off D.a))
    (hk : ∀ y, (k (j y)).val = F.f y.val) :
    ∃ φ : FundamentalGroup Z (j x) →* PrimeQuotient (L.LinkGroup x),
      ∀ g, φ (FundamentalGroup.map j x g) = primeProjection _ g := by
  let r := (retract D.a).comp k
  have H : (r.comp j).Homotopic D.c := by
    obtain ⟨g,hg,he⟩ := F.homotopy
    have he' : r.comp j = g := ContinuousMap.ext fun y =>
      (congrArg (retract D.a) (show k (j y) = ⟨F.f y.val,F.off y⟩ from Subtype.ext (hk y))).trans
        (he y)
    exact he' ▸ hg
  obtain ⟨H⟩ := H
  refine ⟨((carry (H.evalAt x)).trans D.e).toMonoidHom.comp (FundamentalGroup.map r (j x)),?_⟩
  intro g
  have he : FundamentalGroup.map r (j x) (FundamentalGroup.map j x g) =
      FundamentalGroup.map (r.comp j) x g := by rcases g with ⟨⟨p⟩⟩; rfl
  change D.e (carry (H.evalAt x) (FundamentalGroup.map r (j x) (FundamentalGroup.map j x g))) = _
  rw [he,carry_homotopy H,D.realizes]

end Boundary
end Classifier
end TwoLink.External.Meridian
