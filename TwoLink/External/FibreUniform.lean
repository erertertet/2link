module

public import TwoLink.External.FibreThicken

/-!
# A product neighborhood over the entire surgery region

The radius in the two meridian directions is chosen before inserting
the angular chart of the solid torus. It can be taken uniform over
the closure of its image.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.State.Sheet

open Filter Set Function Manifold Ambient Topology Metric MeridianAttach
open scoped Manifold Topology ContDiff

attribute [local instance] FibreBody.hausdorff FibreBody.countable FibreBody.manifold
  Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m : ℕ} {L : TwoLink m} {M : Trace L} {S : M.State} {i : Fin m}
  {B : FibreBody} (A : S.Sheet i B) {K : Set B.X}

structure Product (A : S.Sheet i B) (K : Set B.X) where
  g : B.X × E 2 → S.V.Y
  center : ∀ x, g (x,0) = A.e x
  r : ℝ
  pos : 0 < r
  inj : InjOn g (K ×ˢ ball (0:E 2) r)
  smooth : ∀ q ∈ K ×ˢ ball (0:E 2) r, IsImmersionAt thickModel (𝓡 5) ∞ g q
  into : ∀ q ∈ K ×ˢ ball (0:E 2) r, g q ∈ _root_.interior S.V.region
  value : ∀ q ∈ K ×ˢ ball (0:E 2) r, S.f (g q) = disk M.a i q.2

theorem product (h : S.Regular) (hk : IsCompact K) (hs : K ⊆ _root_.interior B.K) :
    Nonempty (A.Product K) := by
  obtain ⟨G,hG⟩ := S.translations h i
  let T := A.thicken G
  let D := K ×ˢ ({0} : Set (E 2))
  have hi : InjOn T D := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨hy,hv⟩ he
    obtain rfl : u = 0 := hu
    obtain rfl : v = 0 := hv
    rw [show T = A.thicken G from rfl,A.thicken_zero,A.thicken_zero] at he
    exact Prod.ext (A.inj (interior_subset (hs hx)) (interior_subset (hs hy)) he) rfl
  have hm : ∀ q ∈ D, IsImmersionAt thickModel (𝓡 5) ∞ T q := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    obtain rfl : u = 0 := hu
    exact A.thicken_immersion G h hG (hs hx)
  obtain ⟨V,hv,ho,hj⟩ := RegularLevel.uniform_inj (hk.prod isCompact_singleton) hi
    (fun q hq => (hm q hq).continuousAt) (fun q hq => thick_local_inj (hm q hq))
  let W := {q : B.X × E 2 | T q ∈ _root_.interior S.V.region ∧ S.f (T q) = disk M.a i q.2}
  have hw : D ⊆ _root_.interior W := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    obtain rfl : v = 0 := hv
    have hy := hs hx
    have hc : Tendsto T (𝓝 (x,0)) (𝓝 (A.e x)) := by
      simpa only [T,A.thicken_zero] using
        (A.thicken_smooth G (interior_subset hy)).self_of_nhds.continuousAt.tendsto
    have hz := (A.into (interior_subset hy)).2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc (isOpen_interior.mem_nhds (A.interior hy)),
      hc.eventually (S.near hz),A.thicken_read G hG hy] with q hq hf hr
    exact ⟨hq,hf.1.trans (congrArg (disk M.a i) hr)⟩
  let U := V ∩ {q | IsImmersionAt thickModel (𝓡 5) ∞ T q} ∩ _root_.interior W
  have hu : IsOpen U := (ho.inter IsOpen.isImmersionAt).inter isOpen_interior
  have hdu : D ⊆ U := fun q hq => ⟨⟨hv hq,hm q hq⟩,hw hq⟩
  obtain ⟨J,R,_,hr,hJ,hR,hU⟩ := generalized_tube_lemma hk isCompact_singleton hu hdu
  obtain ⟨r,hp,hb⟩ := Metric.mem_nhds_iff.mp (hr.mem_nhds (hR (mem_singleton _)))
  have h' : K ×ˢ ball (0:E 2) r ⊆ U := fun q hq => hU ⟨hJ hq.1,hb hq.2⟩
  exact ⟨⟨T,A.thicken_zero G,r,hp,hj.mono fun _ hq => (h' hq).1.1,
    fun _ hq => (h' hq).1.2,fun _ hq => (interior_subset (s := W) (h' hq).2).1,
    fun _ hq => (interior_subset (s := W) (h' hq).2).2⟩⟩

theorem at_site (h : S.Regular) (P : B.Site) :
    Nonempty (A.Product (closure (range P.t.map))) :=
  A.product h (B.compact.of_isClosed_subset isClosed_closure
    (P.inside.trans interior_subset)) P.inside

end TwoLink.External.Meridian.Trace.State.Sheet
