module

public import TwoLink.External.MeridianStep
public import TwoLink.External.SurgeryLoop

/-!
# Fundamental groups during attachment

At every stage the original group maps onto the current fundamental
group. A representation killing the attached loops descends along
this surjection. Filling every center therefore kills a normally
generating family, while the partial extension result will detect the
homology of the remaining attaching loops.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.MeridianAttach

open Set Metric Topology Function SurgerySpace

variable {B : Type} [TopologicalSpace B] {m : ℕ} {a : Fin m → C(Sphere 1,B)}

namespace Stage

variable (D : Stage a)

def wholeHomeo (h : D.U = univ) : D.Space ≃ₜ Y a :=
  (Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)

variable [PathConnectedSpace B]

theorem Built.connected {D : Stage a} (hD : D.Built) : PathConnectedSpace D.Space := by
  induction hD with
  | start => exact connected_of_equiv (equivalence a)
  | step _ hi ih => exact step_connected _ hi

theorem Built.onto {D : Stage a} (hD : D.Built) (x : B) :
    Surjective (FundamentalGroup.map D.bottom x) := by
  induction hD with
  | start =>
    change Surjective (FundamentalGroup.map (liftBase a) x)
    intro g
    let p : Path (liftBase a x) (liftBase a x) := (deformation a).evalAt (liftBase a x)
    obtain ⟨v,hv⟩ := (carry p).surjective g
    refine ⟨FundamentalGroup.map (retract a) _ v,?_⟩
    have he := carry_homotopy (deformation a) v
    rcases v with ⟨⟨q⟩⟩
    exact he.symm.trans hv
  | @step D hD i hi ih =>
    have := hD.connected
    have := interior_contractible
    have hs := PathCover.surjective (D.left_open i) (D.right_open i).isOpen_range
      (D.full i) (D.common_connected hi) (simple_range (D.right_open i).isEmbedding) (D.bottom x)
    intro g
    obtain ⟨u,rfl⟩ := hs g
    obtain ⟨v,rfl⟩ := ih u
    refine ⟨v,?_⟩
    rcases v with ⟨⟨q⟩⟩
    rfl

variable {P : Type} [Group P] {x : B} {φ : FundamentalGroup B x →* P}

theorem Built.extend {D : Stage a} (hD : D.Built)
    (h : ∀ i, center a i ∈ D.U → Kills φ (a i)) :
    ∃ ψ : FundamentalGroup D.Space (D.bottom x) →* P,
      φ = ψ.comp (FundamentalGroup.map D.bottom x) := by
  induction hD with
  | start =>
    refine ⟨φ.comp (FundamentalGroup.map (retract a) (liftBase a x)),?_⟩
    apply MonoidHom.ext
    rintro ⟨⟨q⟩⟩
    rfl
  | @step D hD i hi ih =>
    have := hD.connected
    have := ring_connected
    obtain ⟨ψ,hψ⟩ := ih fun j hj => h j ((D.mem_add i j).mpr (Or.inl hj))
    have hh : Kills (ψ.comp (FundamentalGroup.map D.bottom x)) (a i) := by
      rw [← hψ]
      exact h i ((D.mem_add i i).mpr (Or.inr rfl))
    have hk : Kills ψ (D.common i) :=
      (hh.push.precomp angle).homotopic (D.common_homotopy i).symm
    let z := Classical.choice (inferInstance : Nonempty Ring)
    let p := PathConnectedSpace.somePath (D.common i z) (D.bottom x)
    obtain ⟨g,hg⟩ := PathCover.extend (D.left_open i) (D.right_open i).isOpen_range
      (D.full i) (D.common_emb i) (D.overlap hi) p ψ (hk z p)
    refine ⟨g,?_⟩
    rw [hψ,hg]
    apply MonoidHom.ext
    rintro ⟨⟨q⟩⟩
    rfl

theorem Built.simple {D : Stage a} (hD : D.Built) (hU : D.U = univ)
    (ν : Fin m → FundamentalGroup B x)
    (ha : ∀ i, RepresentsLoop (a i) (ν i))
    (hn : Subgroup.normalClosure (range ν) = ⊤) :
    SimplyConnectedSpace D.Space := by
  let f := FundamentalGroup.map D.bottom x
  have hf (i) : f (ν i) = 1 := by
    apply (ha i f).mp
    let g : C(Plane,D.Space) :=
      ⟨_,(disk a i).continuous.subtype_mk (fun z => show disk a i z ∈ D.U by rw [hU]; trivial)⟩
    let r : C(Sphere 1,Plane) := ⟨Subtype.val,continuous_subtypeVal⟩
    have he : D.bottom.comp (a i) = g.comp r :=
      ContinuousMap.ext fun z => Subtype.ext (disk_rim a i z).symm
    let id := MonoidHom.id (FundamentalGroup D.Space (D.bottom x))
    have ho : Kills id (D.bottom.comp (a i)) := by
      rw [he]
      exact (show Kills id g from Kills.simple).precomp r
    exact ho.pull
  have hle : Subgroup.normalClosure (range ν) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact hf i
  have hu (g : FundamentalGroup D.Space (D.bottom x)) : g = 1 := by
    obtain ⟨u,rfl⟩ := hD.onto x g
    exact hle (show u ∈ Subgroup.normalClosure _ by rw [hn]; trivial)
  have := hD.connected
  have : Subsingleton (FundamentalGroup D.Space (D.bottom x)) :=
    ⟨fun u v => (hu u).trans (hu v).symm⟩
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,fun y q => Path.Homotopic.Quotient.eq.mp ?_⟩
  have : Subsingleton (FundamentalGroup D.Space y) :=
    (carry (PathConnectedSpace.somePath y (D.bottom x))).injective.subsingleton
  exact congrArg FundamentalGroup.toPath
    (Subsingleton.elim (FundamentalGroup.fromPath ⟦q⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

end Stage

theorem simple [PathConnectedSpace B] (a : Fin m → C(Sphere 1,B)) (x : B)
    (ν : Fin m → FundamentalGroup B x) (ha : ∀ i, RepresentsLoop (a i) (ν i))
    (hn : Subgroup.normalClosure (range ν) = ⊤) : SimplyConnectedSpace (Y a) := by
  obtain ⟨D,hD,h⟩ := Stage.whole a
  have := hD.simple h ν ha hn
  exact (D.wholeHomeo h).symm.toHomotopyEquiv.simplyConnectedSpace

end TwoLink.External.MeridianAttach
