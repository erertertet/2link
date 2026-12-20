module

public import TwoLink.External.HurFaces
public import TwoLink.External.SingularChains

/-!
# Single triangles representing spherical cycles

Fix a basepoint and restrict to triangles whose three edges all equal
the constant edge at that point. Subtracting the constant triangle
gives a cycle. Modulo boundaries these cycles already form a subgroup.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Hur

open Singular

variable {Y : Type} [TopologicalSpace Y] {y : Y}

def Collapsed (y : Y) (σ : Simplex 2 Y) : Prop :=
  ∀ i, face σ i = ContinuousMap.const _ y

theorem collapsed_const (y : Y) : Collapsed y (ContinuousMap.const _ y) := fun _ => rfl

theorem collapsed_iff {σ : Simplex 2 Y} :
    Collapsed y σ ↔ ∀ x, (∃ i, x.weights i = 0) → σ x = y := by
  constructor
  · rintro h x ⟨i,hi⟩
    obtain ⟨z,rfl⟩ := (incl_zero_iff _ _).mp hi
    exact DFunLike.congr_fun (h i) z
  · intro h i
    exact ContinuousMap.ext fun z => h _ ⟨_,incl_zero i z⟩

theorem Collapsed.mk {σ : Simplex 2 Y} (h₀ : face σ 0 = ContinuousMap.const _ y)
    (h₁ : face σ 1 = ContinuousMap.const _ y)
    (h₂ : face σ 2 = ContinuousMap.const _ y) : Collapsed y σ := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

def triangleCycle {σ : Simplex 2 Y} (h : Collapsed y σ) : Cycles 1 Y :=
  ⟨single σ - single (ContinuousMap.const _ y), by
    change d 1 (_ - _) = 0
    rw [map_sub,d_triangle,d_triangle,h 0,h 1,h 2]
    exact sub_self _⟩

/-- A chain is spherical when a single collapsed triangle represents
it up to a boundary. -/
def Spherical (y : Y) (z : Chain 2 Y) : Prop :=
  ∃ (σ : Simplex 2 Y) (h : Collapsed y σ) (w : Chain 3 Y), z = (triangleCycle h).val + d 2 w

theorem spherical_d (y : Y) (w : Chain 3 Y) : Spherical y (d 2 w) :=
  ⟨_,collapsed_const y,w,by simp [triangleCycle]⟩

theorem spherical_triangle {σ : Simplex 2 Y} (h : Collapsed y σ) :
    Spherical y (triangleCycle h).val := ⟨σ,h,0,by simp⟩

theorem Spherical.add {u v : Chain 2 Y} (hu : Spherical y u) (hv : Spherical y v) :
    Spherical y (u + v) := by
  obtain ⟨a,ha,w,rfl⟩ := hu
  obtain ⟨c,hc,t,rfl⟩ := hv
  let e : Simplex 2 Y := ContinuousMap.const _ y
  obtain ⟨σ,h₀,h₂,h₃,hb₀,hb₁,hb₂⟩ :=
    fill₁ (d := e) ((ha 1).trans (hc 0).symm) (ha 2) (hc 2)
  have hb : Collapsed y (face σ 1) :=
    .mk (hb₀.trans (ha 0)) (hb₁.trans (hc 1)) hb₂
  refine ⟨_,hb,w + t + single σ,?_⟩
  change single a - single e + d 2 w + (single c - single e + d 2 t) =
    single (face σ 1) - single e + _
  rw [map_add,map_add,d_tetrahedron,h₀,h₂,h₃]
  abel

theorem Spherical.neg {u : Chain 2 Y} (hu : Spherical y u) : Spherical y (-u) := by
  obtain ⟨c,hc,w,rfl⟩ := hu
  let e : Simplex 2 Y := ContinuousMap.const _ y
  obtain ⟨σ,h₁,h₂,h₃,ha₀,ha₁,ha₂⟩ :=
    fill₀ (b := e) (d := e) (hc 1).symm rfl (hc 2)
  have ha : Collapsed y (face σ 0) := .mk ha₀ (ha₁.trans (hc 0)) ha₂
  refine ⟨_,ha,-w - single σ,?_⟩
  change -(single c - single e + d 2 w) = single (face σ 0) - single e + _
  rw [map_sub,map_neg,d_tetrahedron,h₁,h₂,h₃]
  abel

def spherical (y : Y) : AddSubgroup (Chain 2 Y) where
  carrier := {z | Spherical y z}
  zero_mem' := by simpa using spherical_d y 0
  add_mem' := Spherical.add
  neg_mem' := Spherical.neg

abbrev Residue (y : Y) := Chain 2 Y ⧸ spherical y

def residual (y : Y) : Chain 2 Y →+ Residue y :=
  QuotientAddGroup.mk' (spherical y)

theorem residual_zero_iff (y : Y) (z : Chain 2 Y) :
    residual y z = 0 ↔ Spherical y z := QuotientAddGroup.eq_zero_iff _

def score (y : Y) (σ : Simplex 2 Y) := residual y (single σ)

theorem score_collapsed {σ : Simplex 2 Y} (h : Collapsed y σ) :
    score y σ = score y (ContinuousMap.const _ y) := by
  rw [score,score,← sub_eq_zero,← map_sub,residual_zero_iff]
  exact spherical_triangle h

theorem score_tetra (y : Y) (σ : Simplex 3 Y) :
    score y (face σ 0) - score y (face σ 1) + score y (face σ 2) - score y (face σ 3) = 0 := by
  have h := (residual_zero_iff y _).mpr (spherical_d y (single σ))
  rw [d_tetrahedron,map_sub,map_add,map_sub] at h
  exact h

end TwoLink.External.Hur
