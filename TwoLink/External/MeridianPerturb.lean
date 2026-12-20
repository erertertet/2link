module

public import TwoLink.External.MeridianCollar

/-!
# A simultaneous perturbation of the meridian discs

The chart domains in the five-ball are disjoint. Paste the regularized
coordinate functions back on these domains. The complement of the
finite union of the compact supports provides the last open set. No
point can enter or leave a disc chart during this replacement.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Topology SurgerySpace MeridianAttach RelativeSmooth

variable {m : ℕ} {L : TwoLink m} {T : ProductTube L} {x : L.Complement}
  {D : Classifier T x} {F : D.Boundary}

namespace Classifier.Boundary.Extension

variable (G : F.Extension)

structure Adjustment where
  g : Fin m → E 5 → E 2
  regular : ∀ i, BallRegular (G.domain i) (G.coord i) (g i) (3/4) (1/2) (1/12)
  f : C(E 5,Y D.a)
  eval : ∀ i z, z ∈ G.domain i → f z = disk D.a i (g i z)
  fixed : ∀ z, (∀ i, z ∉ G.domain i) → f z = G.f z

theorem adjust (h : Smooth T) : Nonempty G.Adjustment := by
  choose g hg using G.regularize h
  choose K hk hs he using fun i => (hg i).change.localized
  let U := (⋃ i, K i)ᶜ
  have hu : IsOpen U := (isClosed_iUnion_of_finite fun i => (hk i).isClosed).isOpen_compl
  let v (i : Fin m) := (Subtype.val : G.domain i → E 5)
  let u := (Subtype.val : U → E 5)
  have cov (z : E 5) : z ∈ range u ∨ ∃ i, z ∈ range (v i) := by
    by_cases hz : z ∈ U
    · exact .inl ⟨⟨z,hz⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp hz)
    exact .inr ⟨i,⟨z,(hs i hi).1⟩,rfl⟩
  let A : C(U,Y D.a) := G.f.comp ⟨u,continuous_subtypeVal⟩
  let B (i : Fin m) : C(G.domain i,Y D.a) :=
    (disk D.a i).comp ⟨fun z => g i z.val,continuousOn_iff_continuous_domRestrict.mp
      (hg i).change.continuous⟩
  have agree (y : U) (i : Fin m) (z : G.domain i) (hy : y.val = z.val) : A y = B i z := by
    have hzk : z.val ∉ K i := fun k => y.property (mem_iUnion.mpr ⟨i,hy.symm ▸ k⟩)
    change G.f y.val = disk D.a i (g i z.val)
    rw [hy,he i hzk,G.disk_coord z.property]
  have hd (i j : Fin m) (y : G.domain i) (z : G.domain j) (e : y.val = z.val) : i = j :=
    G.domain_unique y.property (e.symm ▸ z.property)
  obtain ⟨f,hf,hb⟩ := pasteFamily (W := fun i => ↥(G.domain i)) u v hu.isOpenEmbedding_subtypeVal
    (fun i => (G.open_domain i).isOpenEmbedding_subtypeVal) hd cov A B agree
  refine ⟨⟨g,hg,f,fun i z hz => hb i ⟨z,hz⟩,fun z hz => hf ⟨z,?_⟩⟩⟩
  intro k
  obtain ⟨i,hi⟩ := mem_iUnion.mp k
  exact hz i (hs i hi).1

namespace Adjustment

variable {G} (J : G.Adjustment)

lemma small (i : Fin m) (z : E 5) : ‖J.g i z‖ < 1 := by
  by_cases h : z ∈ patch (G.domain i) (G.coord i) (3/4) (1/2)
  · exact ((J.regular i).bounded z h).trans (by norm_num)
  rw [(J.regular i).fixed z h]
  exact G.coord_small i z

theorem disk_iff (i : Fin m) (z : E 5) {v : E 2} (hv : ‖v‖ < 1) :
    J.f z = disk D.a i v ↔ z ∈ G.domain i ∧ J.g i z = v := by
  refine ⟨fun h => ?_,fun ⟨hz,e⟩ => (J.eval i z hz).trans (congrArg (disk D.a i) e)⟩
  by_cases k : ∃ j, z ∈ G.domain j
  · obtain ⟨j,hj⟩ := k
    obtain ⟨rfl,he⟩ := disk_unique D.a hv (h.symm.trans (J.eval j z hj))
    exact ⟨hj,he.symm⟩
  rw [J.fixed z (not_exists.mp k)] at h
  exact (k ⟨i,((G.coord_iff i z hv).mp h).1⟩).elim

theorem centre_iff (i : Fin m) (z : E 5) :
    J.f z = center D.a i ↔ z ∈ G.domain i ∧ J.g i z = 0 :=
  J.disk_iff i z (by simp : ‖(0:E 2)‖ < 1)

lemma unchanged {z : E 5} (hz : 3/4 ≤ ‖z‖) : J.f z = G.f z := by
  by_cases h : ∃ i, z ∈ G.domain i
  · obtain ⟨i,hi⟩ := h
    rw [J.eval i _ hi,(J.regular i).unchanged _ (.inl hz),G.disk_coord hi]
  exact J.fixed z (not_exists.mp h)

theorem ray (y : Sphere 4) {r : ℝ} (hr : 3/4 ≤ r) : J.f (r • y.val) = F.f y := by
  have he : ‖r • y.val‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r),norm_eq_of_mem_sphere y,mul_one]
  rw [J.unchanged (hr.trans_eq he.symm),G.ray _ (by linarith)]

theorem boundary (y : Sphere 4) : J.f y.val = F.f y := by
  simpa using J.ray y (by norm_num : (3:ℝ)/4 ≤ 1)

theorem collar (i : Fin m) {z : E 5} (hz : 3/4 ≤ ‖z‖) {v : E 2} (hv : ‖v‖ < 1) :
    z ∈ G.domain i ∧ J.g i z = v ↔ ∃ p, unit z = T.tubeMap i (p,v) := by
  rw [(J.regular i).unchanged _ (.inl hz),G.collar_iff i (by linarith) hv]

end Adjustment
end Classifier.Boundary.Extension
end TwoLink.External.Meridian
