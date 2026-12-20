module

public import TwoLink.External.MeridianLevel
public import TwoLink.External.SmoothProductTube

/-!
# Disjoint compact three-manifolds with a marked exterior

A trace records the smooth zero levels in the completed five-ball
and the map which produced them. The parameterization at infinity
is literal in the original link coordinates. The part in the closed
ball is compact. No assumption on the topology of the levels is made.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian

open Set Metric Topology SurgerySpace MeridianAttach TwoLink.Algebra

variable {m : ℕ}

structure Trace (L : TwoLink m) where
  x : L.Complement
  T : ProductTube L
  smooth : Smooth T
  P : Fin m → RegularLevel (E 5) (E 2) (E 3)
  compact : ∀ i, IsCompact ((P i).locus ∩ closedBall 0 1)
  separated : Pairwise fun i j => Disjoint (P i).U (P j).U
  small : ∀ i z, z ∈ (P i).U → ‖(P i).g z‖ < 1
  collar : ∀ i z, 3/4 < ‖z‖ → ∀ v : E 2, ‖v‖ < 1 →
    (z ∈ (P i).U ∧ (P i).g z = v ↔ ∃ p, unit z = T.tubeMap i (p,v))
  a : Fin m → C(Sphere 1,PrimeBase x)
  f : C(E 5,Y a)
  fibre : ∀ i z, z ∈ (P i).locus ↔ f z = center a i
  value : ∀ i z, z ∈ (P i).U → f z = disk a i ((P i).g z)
  marked : ∀ {Z : Type} [TopologicalSpace Z] (j : C(L.Complement,Z)) (k : C(Z,Off a)),
    (∀ y, (k (j y)).val = f y.val.val) →
      ∃ φ : FundamentalGroup Z (j x) →* PrimeQuotient (L.LinkGroup x),
        ∀ g, φ (FundamentalGroup.map j x g) = primeProjection _ g

variable {L : TwoLink m}

theorem trace_of_smooth (hm : 2 ≤ m) {T : ProductTube L} (h : Smooth T) : Nonempty (Trace L) := by
  obtain ⟨x⟩ := complement_nonempty hm L
  obtain ⟨D,F,⟨G⟩⟩ := extension T x hm
  obtain ⟨J⟩ := G.adjust h
  choose P he hu hf hv hk using J.regular_level h
  refine ⟨⟨x,T,h,P,hk,?_,?_,?_,D.a,J.f,hf,?_,?_⟩⟩
  · intro i j hij
    exact disjoint_left.mpr fun z hi hj => hij (G.domain_unique (hu _ hi) (hu _ hj))
  · intro i z _
    rw [he]
    exact J.small _ _
  · intro i z hz v hw
    rw [he,← J.collar i hz.le hw]
    exact ⟨fun h => ⟨hu i h.1,h.2⟩,fun h => ⟨hv i z h.1 hz,h.2⟩⟩
  · intro i z hz
    rw [he]
    exact J.eval _ _ (hu _ hz)
  intro Z _ j k h
  exact F.marking j k (fun y => (h y).trans (J.boundary y.val))

theorem trace (hm : 2 ≤ m) (L : TwoLink m) : Nonempty (Trace L) := by
  obtain ⟨T,h⟩ := smoothProductTube hm L
  exact trace_of_smooth hm (T := T) ⟨h,fun i => T.smoothInv i (h i)⟩

namespace Trace

variable (M : Trace L)

theorem disjoint : Pairwise fun i j => Disjoint (M.P i).locus (M.P j).locus :=
  fun _ _ hij => (M.separated hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)

theorem radial (i : Fin m) {z : E 5} (hz : 3/4 < ‖z‖) :
    z ∈ (M.P i).locus ↔ ∃ p, unit z = L.component i p := by
  have h (p : Sphere 2) : M.T.tubeMap i (p,0) = L.component i p := M.T.zero i p
  simp only [RegularLevel.locus,mem_ofPred_eq,M.collar i z hz 0 (by simp),h]

theorem boundary (i : Fin m) (y : Sphere 4) :
    y.val ∈ (M.P i).locus ↔ y ∈ range (L.component i) := by
  have hn : unit y.val = y := by simpa using unit_smul y (by norm_num : (0:ℝ) < 1)
  rw [M.radial i (by rw [norm_eq_of_mem_sphere y];norm_num),hn]
  simp only [mem_range,eq_comm]

abbrev Exterior := ↥((⋃ i, (M.P i).locus)ᶜ : Set (E 5))

theorem rim_off (y : L.Complement) : y.val.val ∈ (⋃ i, (M.P i).locus)ᶜ := by
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact y.property (mem_iUnion.mpr ⟨i,(M.boundary i y.val).mp hi⟩)

def inclusion : C(L.Complement,M.Exterior) :=
  ⟨_,continuous_subtypeVal.subtypeVal.subtype_mk M.rim_off⟩

theorem off (z : M.Exterior) : M.f z.val ∉ range (center M.a) := by
  rintro ⟨i,hi⟩
  exact z.property (mem_iUnion.mpr ⟨i,(M.fibre i z.val).mpr hi.symm⟩)

def mapOff : C(M.Exterior,Off M.a) :=
  ⟨_,(M.f.continuous.comp continuous_subtypeVal).subtype_mk M.off⟩

theorem exterior_mark :
    ∃ φ : FundamentalGroup M.Exterior (M.inclusion M.x) →* PrimeQuotient (L.LinkGroup M.x),
      φ.comp (FundamentalGroup.map M.inclusion M.x) = primeProjection (L.LinkGroup M.x) := by
  obtain ⟨φ,hφ⟩ := M.marked M.inclusion M.mapOff (fun _ => rfl)
  exact ⟨φ,MonoidHom.ext hφ⟩

theorem normal_value (i : Fin m) (z : M.Exterior) (hz : z.val ∈ (M.P i).U) :
    retract M.a (M.mapOff z) = M.a i (unit ((M.P i).g z.val)) := by
  change project M.a (M.f z.val) = _
  rw [M.value i _ hz,project_disk]

end Trace
end TwoLink.External.Meridian
