module

public import TwoLink.External.MorseMergeBarrier

/-!
# Contact of two sides at the first escape level

At the escape height, the open component of the chosen minimum
and the rest of the strict sublevel meet in their closures. Otherwise
a compact neighborhood separating them has a strictly higher
frontier, contradicting the definition of the escape height.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Morse.Merge

open scoped Topology
open Set Function Filter

variable {X : Type} [TopologicalSpace X] {S W K D : Set X} {x y : X}
    {f : X → ℝ} {a : ℝ}

def below (f : X → ℝ) (a : ℝ) := f ⁻¹' Iio a

lemma below_open (hf : Continuous f) (a : ℝ) : IsOpen (below f a) := isOpen_Iio.preimage hf

structure Sides (f : X → ℝ) (V : Set X) (y : X) : Prop where
  left : IsOpen V
  right : IsOpen (below f (f y) \ V)
  sub : V ⊆ below f (f y)
  touchLeft : y ∈ closure V
  touchRight : y ∈ closure (below f (f y) \ V)

structure Contact (f : X → ℝ) (K : Set X) (x y : X) (V : Set X) : Prop extends Sides f V y where
  mem : x ∈ V
  inside : V ⊆ interior K
  unique : ∀ z ∈ V, IsLocalMin f z → z = x

lemma disjoint_closure (ho : IsOpen S) (hd : Disjoint S W) :
    Disjoint S (closure W) :=
  disjoint_left.mpr fun _ hs hw => (mem_closure_iff.mp hw S ho hs).elim
    (fun _ h => disjoint_left.mp hd h.1 h.2)

lemma level_eq (hf : Continuous f) (hv : IsOpen S) (hs : S ⊆ below f a)
    (ho : IsOpen (below f a \ S)) (hy : y ∈ closure S ∩ closure (below f a \ S)) :
    f y = a := by
  have hh : closure S ⊆ f ⁻¹' Iic a := closure_minimal
    (hs.trans (preimage_mono Iio_subset_Iic_self)) (isClosed_Iic.preimage hf)
  refine le_antisymm (hh hy.1) (le_of_not_gt fun h => ?_)
  by_cases h' : y ∈ S
  · exact disjoint_left.mp (disjoint_closure hv disjoint_sdiff_right) h' hy.2
  exact disjoint_left.mp (disjoint_closure ho disjoint_sdiff_left) ⟨h,h'⟩ hy.1

variable [LocallyPathConnectedSpace X]

lemma open_rest (ho : IsOpen S) (x : X) : IsOpen (S \ pathComponentIn S x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  refine mem_of_superset ((ho.pathComponentIn z).mem_nhds (mem_pathComponentIn_self hz.1)) ?_
  intro w hw
  exact ⟨pathComponentIn_subset hw,fun h => hz.2 (JoinedIn.trans h (JoinedIn.symm hw))⟩

variable [T2Space X] [LocallyCompactSpace X]

omit [LocallyPathConnectedSpace X] in
lemma meet (hf : Continuous f) (hne : (escape f x D).Nonempty)
    (ha : a = sInf (escape f x D)) (hx : x ∈ S) (hs : IsCompact (closure S))
    (hd : D ⊆ below f a \ S)
    (hm : ∀ z, f z = a → ¬IsLocalMin f z) :
    (closure S ∩ closure (below f a \ S)).Nonempty := by
  by_contra hn
  have hh : closure S ⊆ (closure (below f a \ S))ᶜ :=
    fun z hz hz' => hn ⟨z,hz,hz'⟩
  obtain ⟨W,hw,hS,hu⟩ := exists_compact_between hs isClosed_closure.isOpen_compl hh
  have he (z : X) (hz : z ∈ frontier W) : a < f z := by
    rw [hw.isClosed.frontier_eq] at hz
    have hl : z ∉ closure S := fun h => hz.2 (hS h)
    have hr : z ∉ closure (below f a \ S) := hu hz.1
    have hc : z ∉ closure (below f a) := by
      have hh : below f a ⊆ S ∪ (below f a \ S) :=
        fun w hw => or_iff_not_imp_left.mpr fun hn => ⟨hw,hn⟩
      intro hc
      have hz' := closure_mono hh hc
      rw [closure_union] at hz'
      exact hz'.elim hl hr
    have hs : ∀ᶠ w in 𝓝 z, a ≤ f w := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with w hw
      exact le_of_not_gt (fun hu => hw (subset_closure hu))
    exact hs.self_of_nhds.lt_of_ne (fun h => hm z h.symm (by rwa [h] at hs))
  have hb := barrier hf hw (hS (subset_closure hx)) (fun _ hz h => hu hz (subset_closure (hd h)))
    he hne
  exact hb.ne ha


theorem contact (hf : Continuous f) (hk : IsCompact K) (hc : IsPathConnected K)
    (hx : x ∈ interior K) (hs : ∀ᶠ z in 𝓝 x, z ≠ x → f x < f z)
    (hd : (K ∩ D).Nonempty) (hl : ∀ z ∈ D, f z < f x)
    (ht : ∀ z ∈ K, f z ≤ 1) (hw : ∀ z ∈ frontier K, 1 ≤ f z ∨ z ∈ D)
    (hm : ∀ z ∈ K, IsLocalMin f z → z = x ∨ z ∈ D)
    (hp : ∀ z, f x < f z → f z ≤ 1 → ¬IsLocalMin f z) :
    ∃ y ∈ K, ∃ V, Contact f K x y V := by
  let a := sInf (escape f x D)
  let U := below f a
  let V := pathComponentIn U x
  have hne : (escape f x D).Nonempty :=
    ⟨2,escape_exists hc (interior_subset hx) hd ht (by norm_num)⟩
  have ha : f x < a := level_gt hf hs hl hne
  have hb : a ≤ 1 := level_le hc (interior_subset hx) hd ht
  have hu : x ∈ U := ha
  have hv : x ∈ V := mem_pathComponentIn_self hu
  have ho := below_open hf a
  have hV : IsOpen V := ho.pathComponentIn x
  have hW : IsOpen (U \ V) := open_rest ho x
  have hD (z : X) (hz : z ∈ D) : z ∉ V :=
    fun hj => not_escape hf x D ⟨z,hz,hj⟩
  have hi : V ⊆ interior K := by
    apply no_exit (isPathConnected_pathComponentIn hu).isConnected.isPreconnected hv hx
    intro z hz h
    have hh : f z < a := pathComponentIn_subset hz
    exact (hw z h).elim (fun h' => hh.not_ge (hb.trans h')) (fun h' => hD _ h' hz)
  have hsub : closure V ⊆ K := closure_minimal (hi.trans interior_subset) hk.isClosed
  have h₁ : D ⊆ U \ V := fun z hz => ⟨(hl _ hz).trans ha,hD z hz⟩
  obtain ⟨y,hy⟩ := meet hf hne (show a = _ from rfl) hv
    (hk.of_isClosed_subset isClosed_closure hsub) h₁
    (fun z hz => hp z (ha.trans_eq hz.symm) (hz.trans_le hb))
  have he := level_eq hf hV pathComponentIn_subset hW hy
  have h₂ : Sides f V y := by
    refine ⟨hV,?_,?_,hy.1,?_⟩ <;> rw [he]
    · exact hW
    · exact pathComponentIn_subset
    exact hy.2
  exact ⟨y,hsub hy.1,V,h₂,hv,hi,fun z hz h => (hm z (interior_subset (hi hz)) h).resolve_right
    (fun h' => hD _ h' hz)⟩

end TwoLink.External.Morse.Merge
