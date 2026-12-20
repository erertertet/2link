module

public import TwoLink.External.HigherHurProof
public import TwoLink.External.SphereTriangle

/-!
# Vanishing criteria for maps from spheres

The quotient of a simplex by its boundary is a sphere. A relative
contraction descends through this quotient, keeping the collapsed
boundary fixed. We obtain a based null homotopy whenever the induced
homology map is zero and the intermediate homology groups vanish.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.HigherHur

open Singular Topology SimplexSphere
local notation "I" => unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {y : X}

def Based.map (a : Based n y) (f : C(X,Y)) : Based n (f y) :=
  ⟨f.comp a.simplex,fun i => ContinuousMap.ext fun x =>
    congrArg f (DFunLike.congr_fun (a.on_face i) x)⟩

theorem Based.map_cls (a : Based n y) (f : C(X,Y)) :
    (a.map f).cls = Ambient.push (n+1) f a.cls := by
  rw [cls,cls,push_classOf]
  congr 1
  apply Subtype.ext
  rw [pushCycles_val]
  change _ = push (n+1) f (_ - _)
  rw [map_sub,push_single,push_single]
  rfl

def model (p : Sphere (n+1)) : Based n p :=
  ⟨⟨collapse p,continuous_collapse p⟩,fun i => ContinuousMap.ext fun x => by
    change collapse p (incl i x) = p
    rw [collapse,ite_eq_right ((outside_iff _).mpr ⟨i,Hur.incl_zero i x⟩)]⟩

theorem descend (p : Sphere (n+1)) (f : C(Sphere (n+1),X))
    (h : ((model p).map f).Relative) :
    f.HomotopicRel (.const _ (f p)) {p} := by
  obtain ⟨H,hH⟩ := h
  let q : C(I × Delta (n+1),I × Sphere (n+1)) :=
    ⟨Prod.map id (collapse p),continuous_id.prodMap (continuous_collapse p)⟩
  have hq : IsQuotientMap q := by
    apply q.continuous.isClosedMap.isQuotientMap q.continuous
    rintro ⟨t,z⟩
    obtain ⟨x,rfl⟩ := (quotient p).surjective z
    exact ⟨(t,x),rfl⟩
  have hb (t : I) (x : Delta (n+1)) (hx : ∃ i, x.weights i = 0) : H (t,x) = f p := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨z,rfl⟩ := (Hur.incl_zero_iff _ _).mp hi
    exact hH t i z
  have hfac : Function.FactorsThrough H.toContinuousMap q := by
    rintro ⟨t,x⟩ ⟨s,z⟩ he
    have ht : t = s := congrArg Prod.fst he
    subst s
    exact factors p (f p) (fun x => H (t,x)) (hb t) (congrArg Prod.snd he)
  let F := hq.lift H.toContinuousMap hfac
  have he (t x) : F (t,collapse p x) = H (t,x) :=
    DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hfac) (t,x)
  refine ⟨⟨⟨F,?_,?_⟩,?_⟩⟩
  · intro z
    obtain ⟨x,rfl⟩ := (quotient p).surjective z
    exact (he 0 x).trans (H.apply_zero x)
  · intro z
    obtain ⟨x,rfl⟩ := (quotient p).surjective z
    exact (he 1 x).trans (H.apply_one x)
  · intro t z hz
    obtain rfl : z = p := hz
    change F (t,z) = f z
    let b : Delta n := .single 0
    have hp : collapse z (incl 0 b) = z := DFunLike.congr_fun ((model z).on_face 0) b
    exact (congrArg (fun u => F (t,u)) hp.symm).trans ((he _ _).trans (hH t 0 b))

variable [SimplyConnectedSpace X]

theorem based_null (p : Sphere (n+2)) (f : C(Sphere (n+2),X))
    (h : Vanish X (n+1)) (hf : Ambient.push (n+2) f (model p).cls = 0) :
    f.HomotopicRel (.const _ (f p)) {p} := by
  apply descend p f
  apply Based.relative_of_zero _ h
  rwa [Based.map_cls]

theorem null (h : Vanish X (n+2)) (f : C(Sphere (n+2),X)) (x : X) :
    f.Homotopic (.const _ x) := by
  have := h n le_rfl
  let p : Sphere (n+2) := Classical.choice
    ((NormedSpace.sphere_nonempty (x := (0 : E (n+3))) (r := 1)).mpr zero_le_one).coe_sort
  have : Nonempty (Sphere (n+2)) := ⟨p⟩
  exact (based_null p f (fun k hk => h k (by omega)) (Subsingleton.elim _ _)).homotopic.trans
    (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _))

theorem null_two [Subsingleton (Ambient.H₂ X)] (f : C(Sphere 2,X)) (x : X) :
    f.Homotopic (.const _ x) := by
  apply null (n := 0) _ f x
  intro k hk
  obtain rfl : k = 0 := by omega
  infer_instance

theorem null_three [Subsingleton (Ambient.H₂ X)] [Subsingleton (Ambient.H 3 X)]
    (f : C(Sphere 3,X)) (x : X) : f.Homotopic (.const _ x) := by
  apply null (n := 1) _ f x
  intro k hk
  have := Nat.le_of_add_le_add_right hk
  interval_cases k <;> infer_instance

theorem null_four [Subsingleton (Ambient.H₂ X)] [Subsingleton (Ambient.H 3 X)]
    [Subsingleton (Ambient.H 4 X)] (f : C(Sphere 4,X)) (x : X) : f.Homotopic (.const _ x) := by
  apply null (n := 2) _ f x
  intro k hk
  have := Nat.le_of_add_le_add_right hk
  interval_cases k <;> infer_instance

end TwoLink.External.HigherHur
