module

public import TwoLink.External.MilnorMeridian
public import TwoLink.External.MilnorHomology
public import TwoLink.Ambient.Targets

/-!
# A meridional classifying map for every two-link

The classifying map realizes the prime projection. On each entire
punctured tube it is homotopic to an attaching loop evaluated at the
normal direction. The attaching loops normally generate the fundamental
group and give a basis on integral abelianization.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Milnor Set SurgerySpace TwoLink.Algebra

variable {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group P]

lemma represents_map [PathConnectedSpace X] (f : C(X,Y)) {x : X} {z : FundamentalGroup X x}
    {a : C(Sphere 1,X)} (h : RepresentsLoop a z) :
    RepresentsLoop (f.comp a) (FundamentalGroup.map f x z) := by
  intro G _ ψ
  rw [← MonoidHom.comp_apply,← h]
  exact ⟨Kills.pull,Kills.push⟩

lemma abelian_equiv {Q : Type} [Group Q] (e : P ≃* Q) :
    Function.Bijective (Group.Abelianization.map e.toMonoidHom) := by
  have h {A C : Type} [Group A] [Group C] (j : A ≃* C) (v : Group.Abelianization A) :
      Group.Abelianization.map j.symm.toMonoidHom (Group.Abelianization.map j.toMonoidHom v) = v := by
    obtain ⟨w,rfl⟩ := Group.Abelianization.surjective_of A v
    simp
  exact ⟨(show Function.LeftInverse (Group.Abelianization.map e.symm.toMonoidHom)
    (Group.Abelianization.map e.toMonoidHom) from h e).injective,
    fun v => ⟨_,h e.symm v⟩⟩

variable {m : ℕ} {L : TwoLink m} (T : ProductTube L) (x : L.Complement)

abbrev PrimeBase (x : L.Complement) := Base (PrimeQuotient (L.LinkGroup x))

structure Classifier where
  c : C(L.Complement,PrimeBase x)
  e : FundamentalGroup (PrimeBase x) (c x) ≃* PrimeQuotient (L.LinkGroup x)
  realizes : ∀ g, e (FundamentalGroup.map c x g) = primeProjection _ g
  a : Fin m → C(Sphere 1,PrimeBase x)
  deform : ∀ i, ((a i).comp ContinuousMap.snd).Homotopic (c.comp (punctured T i))
  ν : Fin m → FundamentalGroup (PrimeBase x) (c x)
  loops : ∀ i, RepresentsLoop (a i) (ν i)
  normal : Subgroup.normalClosure (range ν) = ⊤
  basis : AbelianBasis ν

theorem attaching_maps [LocallyPathConnectedSpace L.Complement] {S : VK.Transport L.Complement P}
    (R : Rows S) (hR : R.Supported 0) :
    ∃ a : Fin m → C(Sphere 1,Base P), ∀ i,
      ((a i).comp ContinuousMap.snd).Homotopic (R.classify.comp (punctured T i)) := by
  have := simple_axis
  have := Winding.circle.pathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (E 1) (Sphere 1)
  have := ChartedSpace.locallyPathConnectedSpace (E 2) (Sphere 2)
  have := (convex_Ioi (𝕜 := ℝ) (0:ℝ)).locallyPathConnectedSpace
  have h (i : Fin m) : Nonempty (Rows (S.pull (circle T i))) :=
    rows _ (chart_neighborhood (d := 1))
  let D i := (h i).some
  refine ⟨fun i => ((D i).place 1 (by decide)).classify,fun i => ?_⟩
  exact (Rows.split_factor hR (punctured T i) origin _ ((D i).placed 1 (by decide))).symm

theorem classifier (hm : 2 ≤ m) : Nonempty (Classifier T x) := by
  let V : TopologicalSpace.Opens (Sphere 4) := ⟨L.carrierᶜ,isOpen_complement L⟩
  let : ChartedSpace (E 4) L.Complement := inferInstanceAs (ChartedSpace (E 4) V)
  have := ChartedSpace.locallyPathConnectedSpace (E 4) L.Complement
  have := T.connected hm
  let q := primeProjection (L.LinkGroup x)
  obtain ⟨S,hS⟩ := VK.Transport.realize q
  obtain ⟨R⟩ := rows S (chart_neighborhood (d := 4))
  let U := R.place 0 (by decide)
  let c := U.classify
  let e : FundamentalGroup (PrimeBase x) (c x) ≃* PrimeQuotient (L.LinkGroup x) :=
    Milnor.group (U.point x)
  have he (g : L.LinkGroup x) : e (FundamentalGroup.map c x g) = q g :=
    (U.classify_map x g).trans (hS g)
  obtain ⟨a,ha⟩ := attaching_maps T U (R.placed 0 (by decide))
  obtain ⟨μ,hn,hμ⟩ := normal T x
  have hb := T.basis hm hn
  have hmap : FundamentalGroup.map c x = e.symm.toMonoidHom.comp q := by
    apply MonoidHom.ext
    intro g
    exact (e.symm_apply_eq.mpr (he g).symm).symm
  refine ⟨⟨c,e,he,a,ha,FundamentalGroup.map c x ∘ μ,?_,?_,?_⟩⟩
  · intro i
    apply RepresentsLoop.homotopic (represents_map c (hμ i))
    exact (ha i).comp (ContinuousMap.Homotopic.refl (fiber origin))
  · apply normal_generators_map hn
    rw [hmap]
    exact e.symm.surjective.comp (primeProjection_surjective _)
  apply (Ambient.basis_comp _ hb).mpr
  rw [hmap,← Group.Abelianization.map_comp]
  exact (abelian_equiv e.symm).comp (primeProjection_abelianization hb)

end TwoLink.External.Meridian
