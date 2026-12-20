module

public import TwoLink.External.ComplementNormal
public import TwoLink.External.VKTransport

/-!
# Extending a representation across open sets

Represent a homomorphism on the central open set by transport along
paths, using a path from a fixed basepoint to every point. On each
overlap these paths may be chosen by passing through a single point.
Trivial monodromy on the overlap then makes this transport agree with
the constant transport on the added open set.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.VK

open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup FiniteCover

variable {X A B D ι G : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace D] [Group G]

namespace Transport

variable (T : Transport X G)

def classVal {x y : X} : Path.Homotopic.Quotient x y → G :=
  Quotient.lift (s := Path.Homotopic.setoid x y) T.val (fun _ _ h => T.homotopic h)

/-- Restrict transport to loops and descend to homotopy classes. -/
def representation (x : X) : FundamentalGroup X x →* G where
  toFun g := T.classVal g.toPath
  map_one' := T.refl x
  map_mul' p q := by
    change T.classVal (q.toPath.trans p.toPath) = T.classVal p.toPath * T.classVal q.toPath
    obtain ⟨u,hu⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
    obtain ⟨v,hv⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
    rw [← hu,← hv,← Path.Homotopic.Quotient.mk_trans]
    exact T.trans v u

def asPath (p : C(I,X)) : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩

def curve (p : C(I,X)) : G := T.val (asPath p)

theorem curve_path {x y : X} (p : Path x y) : T.curve p.toContinuousMap = T.val p := by
  have h {s t : X} (hs : s = x) (ht : t = y) : T.val (p.cast hs ht) = T.val p := by
    subst s t
    rfl
  exact h p.source p.target

theorem curve_const (x : X) : T.curve (ContinuousMap.const I x) = 1 := T.refl x

theorem square (F : C(I × I,X)) :
    T.curve (row F 1) * T.curve (col F 0) = T.curve (col F 1) * T.curve (row F 0) := by
  let left (t : I) : Path ((0:I),t) ((1:I),t) :=
    ⟨⟨fun s => (s,t),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  let down (s : I) : Path (s,(0:I)) (s,(1:I)) :=
    ⟨⟨fun t => (s,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, (0:I).property⟩
  have : SimplyConnectedSpace (I × I) := ProductTube.simplyConnected_prod
  have h := (SimplyConnectedSpace.paths_homotopic ((left 0).trans (down 1))
    ((down 0).trans (left 1))).map F
  rw [Path.map_trans, Path.map_trans] at h
  have eq := T.homotopic h
  rw [T.trans,T.trans] at eq
  exact eq

/-- Change basepoints to obtain transport on all paths. -/
def ofBased {a : A} (r : ∀ x : A, Path a x) (φ : FundamentalGroup A a →* G) :
    Transport A G where
  val {x y} p := φ (close (r x) (r y) (pathClass p))
  refl x := by
    rw [close,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm]
    exact map_one φ
  trans p q := by
    rw [Path.Homotopic.Quotient.mk_trans, close_trans _ (r _) _, map_mul]
  homotopic h := by rw [Path.Homotopic.Quotient.eq.mpr h]

theorem ofBased_loop {a : A} (r : ∀ x : A, Path a x) (φ : FundamentalGroup A a →* G)
    (q : Path a a) :
    (ofBased r φ).val q = (φ (fromPath (pathClass (r a))))⁻¹ *
      (φ (fromPath (pathClass q)) * φ (fromPath (pathClass (r a)))) := by
  rw [← map_mul, ← map_inv, ← map_mul]
  rfl

end Transport

/-- Lift through an embedding when the entire image lies in its range. -/
theorem lift_map {u : C(A,X)} (hu : Topology.IsEmbedding u)
    (p : C(B,X)) (hp : Set.range p ⊆ Set.range u) : ∃ q : C(B,A), u.comp q = p := by
  choose q hq using fun b => hp ⟨b,rfl⟩
  have he : (u ∘ q) = p := funext hq
  exact ⟨⟨q,hu.continuous_iff.mpr (he.symm ▸ p.continuous)⟩,ContinuousMap.ext hq⟩

open Classical in
def extendVal {u : C(A,X)} (hu : Topology.IsEmbedding u) (T : Transport A G) (p : C(I,X)) :
    G :=
  if h : Set.range p ⊆ Set.range u then T.curve (Classical.choose (lift_map hu p h)) else 1

theorem extendVal_comp {u : C(A,X)} (hu : Topology.IsEmbedding u) (T : Transport A G)
    (q : C(I,A)) : extendVal hu T (u.comp q) = T.curve q := by
  have h : Set.range (u.comp q) ⊆ Set.range u := Set.range_subset_iff.mpr fun s => ⟨q s,rfl⟩
  rw [extendVal,dite_eq_left h]
  congr 1
  apply ContinuousMap.ext
  intro t
  exact hu.injective (DFunLike.congr_fun (Classical.choose_spec (lift_map hu _ h)) t)

/-- A transport vanishing on each overlap extends to the entire space.
No conditions on the intersections of the extra open sets are needed. -/
theorem extend_transport {u : C(A,X)} (hu : Topology.IsOpenEmbedding u)
    {V : ι → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x, x ∈ Set.range u ∨ ∃ i, x ∈ V i)
    (T : Transport A G)
    (ht : ∀ i (p : C(I,A)), Set.range (u.comp p) ⊆ V i → T.curve p = 1) :
    ∃ S : Transport X G, ∀ x y (p : Path x y), S.val (p.map u.continuous) = T.val p := by
  let U : Option ι → Set X
    | none => Set.range u
    | some i => V i
  have hU : ∀ i, IsOpen (U i)
    | none => hu.isOpen_range
    | some i => ho i
  have hcover (x : X) : ∃ i, x ∈ U i := by
    rcases hc x with h | ⟨i,h⟩
    · exact ⟨none,h⟩
    · exact ⟨some i,h⟩
  have hunit (x : X) : extendVal hu.isEmbedding T (ContinuousMap.const I x) = 1 := by
    by_cases h : x ∈ Set.range u
    · obtain ⟨y,rfl⟩ := h
      rw [← ContinuousMap.comp_const, extendVal_comp, T.curve_const]
    rw [extendVal,dite_eq_right]
    exact fun he => h (he ⟨0,rfl⟩)
  have hV (i : ι) (p : C(I,X)) (hp : Set.range p ⊆ V i) : extendVal hu.isEmbedding T p = 1 := by
    by_cases h : Set.range p ⊆ Set.range u
    · obtain ⟨q,rfl⟩ := lift_map hu.isEmbedding p h
      rw [extendVal_comp]
      exact ht i q hp
    rw [extendVal,dite_eq_right h]
  let W : LocalRule U G := {
    weight := extendVal hu.isEmbedding T
    unit := hunit
    square := by
      intro i F h
      cases i with
      | none =>
        obtain ⟨F,rfl⟩ := lift_map hu.isEmbedding F h
        have hr (s : I) : row (u.comp F) s = u.comp (row F s) := rfl
        have hc (s : I) : col (u.comp F) s = u.comp (col F s) := rfl
        simp only [hr,hc,extendVal_comp]
        exact T.square F
      | some i =>
        have hr (s : I) := hV i (row F s) (Set.range_subset_iff.mpr fun t => h ⟨(s,t),rfl⟩)
        have hc (t : I) := hV i (col F t) (Set.range_subset_iff.mpr fun s => h ⟨(s,t),rfl⟩)
        rw [hr,hr,hc,hc] }
  refine ⟨W.transport hU hcover, ?_⟩
  intro x y p
  rw [W.transport_eq hU hcover none _ (Set.range_subset_iff.mpr fun t => ⟨p t,rfl⟩)]
  exact (extendVal_comp hu.isEmbedding T p.toContinuousMap).trans (T.curve_path p)

/-- A based representation extends if one choice of paths from the
basepoint makes its transport trivial on the overlaps. -/
theorem extend_representation {u : C(A,X)} (hu : Topology.IsOpenEmbedding u)
    {V : ι → Set X} (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x, x ∈ Set.range u ∨ ∃ i, x ∈ V i)
    {a : A} (r : ∀ x : A, Path a x) (φ : FundamentalGroup A a →* G)
    (ht : ∀ i (p : C(I,A)), Set.range (u.comp p) ⊆ V i → (Transport.ofBased r φ).curve p = 1) :
    ∃ ψ : FundamentalGroup X (u a) →* G, φ = ψ.comp (FundamentalGroup.map u a) := by
  obtain ⟨S,hS⟩ := extend_transport hu ho hc (Transport.ofBased r φ) ht
  let c := φ (fromPath (pathClass (r a)))
  refine ⟨(MulAut.conj c).toMonoidHom.comp (S.representation (u a)), ?_⟩
  apply MonoidHom.ext
  intro g
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have he : fromPath (pathClass p) = g := congrArg fromPath hp
  rw [← he]
  change φ (fromPath (pathClass p)) = MulAut.conj c (S.val (p.map u.continuous))
  rw [hS, Transport.ofBased_loop, MulAut.conj_apply]
  simp [c,mul_assoc]

theorem overlap_paths [PathConnectedSpace A] [PathConnectedSpace D]
    (w : ι → C(D,A)) (hw : ∀ i, Function.Injective (w i))
    (hd : Pairwise fun i j => Disjoint (Set.range (w i)) (Set.range (w j)))
    (a : A) (d : D) (p : ∀ i, Path (w i d) a) :
    ∃ r : ∀ x : A, Path a x, ∀ i y, ∃ l : Path d y,
      r (w i y) = (p i).symm.trans (l.map (w i).continuous) := by
  have paths (x : A) : ∃ q : Path a x, ∀ i y, w i y = x → ∃ l : Path d y,
      q.toContinuousMap = ((p i).symm.trans (l.map (w i).continuous)).toContinuousMap := by
    by_cases h : ∃ i y, w i y = x
    · obtain ⟨i,y,rfl⟩ := h
      let l := PathConnectedSpace.somePath d y
      refine ⟨(p i).symm.trans (l.map (w i).continuous), ?_⟩
      intro j z he
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hd hne) ⟨y,rfl⟩ ⟨z,he⟩
      subst j
      obtain rfl := hw i he
      exact ⟨l,rfl⟩
    exact ⟨PathConnectedSpace.somePath a x,fun i y hy => (h ⟨i,y,hy⟩).elim⟩
  choose r hr using paths
  refine ⟨r,fun i y => ?_⟩
  obtain ⟨l,hl⟩ := hr _ i y rfl
  exact ⟨l,Path.ext (funext fun t => DFunLike.congr_fun hl t)⟩

theorem overlap_trivial {w : C(D,A)} {a : A} {d : D} (p : Path (w d) a)
    (r : ∀ x : A, Path a x)
    (hr : ∀ y, ∃ l : Path d y, r (w y) = p.symm.trans (l.map w.continuous))
    (φ : FundamentalGroup A a →* G)
    (hφ : ∀ g, φ (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map w d g)) = 1)
    (q : C(I,D)) : (Transport.ofBased r φ).curve (w.comp q) = 1 := by
  obtain ⟨l,hl⟩ := hr (q 0)
  obtain ⟨v,hv⟩ := hr (q 1)
  let z := Transport.asPath q
  change φ (close (r (w (q 0))) (r (w (q 1))) (pathClass (z.map w.continuous))) = 1
  rw [hl,hv,close_extend,Path.map_symm,← Path.map_trans,← Path.map_trans]
  let g := fromPath (pathClass ((l.trans z).trans v.symm))
  rw [close,← Path.Homotopic.Quotient.mk_symm,Path.symm_symm,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  exact hφ g

end TwoLink.External.VK

namespace TwoLink.External

open VK

/-- Van Kampen extension for a central open set and a family of
disjoint attached open sets with path connected overlaps. -/
theorem vanKampenExtension : VanKampenExtension := by
  intro X A B D ι _ _ _ _ _ _ _ _ u v e w hu hv he comm hint dis cover a d p G _ φ hφ
  have hw (i : ι) : Topology.IsOpenEmbedding (w i) := by
    apply Topology.IsOpenEmbedding.of_comp _ hu
    rw [show (u ∘ w i) = (v i ∘ e) from funext (comm i)]
    exact (hv i).comp he
  have hd : Pairwise (fun i j => Disjoint (Set.range (w i)) (Set.range (w j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    exact Set.disjoint_left.mp (dis hij) ⟨e s,(comm i s).symm⟩
      ⟨e t,(comm j t).symm.trans (congrArg u ht)⟩
  obtain ⟨r,hr⟩ := overlap_paths w (fun i => (hw i).injective) hd a d p
  apply extend_representation hu (V := fun i => Set.range (v i))
    (fun i => (hv i).isOpen_range) cover r φ
  intro i q hq
  have h : Set.range q ⊆ Set.range (w i) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨b,hb⟩ := hq ⟨t,rfl⟩
    obtain ⟨s,rfl⟩ := (hint i b).mp ⟨q t,hb.symm⟩
    exact ⟨s,hu.injective ((comm i s).trans hb)⟩
  obtain ⟨l,rfl⟩ := lift_map (hw i).isEmbedding q h
  exact overlap_trivial (p i) r (hr i) φ (hφ i) l

theorem normalGenerators_of_tube {m : ℕ} {L : TwoLink m} (T : ProductTube L)
    (hm : 2 ≤ m) (x : L.Complement) :
    ∃ μ : Fin m → L.LinkGroup x, Subgroup.normalClosure (Set.range μ) = ⊤ := by
  have := T.connected hm
  exact T.normalGenerators vanKampenExtension (isOpen_complement L) x

theorem complementFacts_of_tubes (alex : AlexanderSpheres) (hur : DegreeOne)
    (hopf : HopfSurjection)
    (tubes : ∀ (n : ℕ), 2 ≤ n → ∀ L : TwoLink n, Nonempty (ProductTube L)) :
    ComplementFacts :=
  complementFacts_of_homology alex hur hopf tubes vanKampenExtension

end TwoLink.External
