module

public import TwoLink.External.DiagGenerator
public import TwoLink.External.ComplementDiscrete

/-!
# Orientation signs of the local diagonal indices

On a smaller chart every chart index with integral image is a generator.
To compare indices, use the kernel of the smaller chart's index and
surjectivity on the smaller square. The unique sign obtained locally is
constant near each base point of the overlap.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Diag

open Singular Set Filter
open scoped Topology

theorem sign_of_surjective {A : Type} [AddCommGroup A] (f g : A →+ ℤ)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : ∀ x, f x = 0 → g x = 0) : ∃ s : ℤˣ, ∀ x, g x = (s : ℤ) * f x := by
  obtain ⟨a,ha⟩ := hf 1
  have h (x : A) : g x = g a * f x := by
    have hzero : f (x - f x • a) = 0 := by rw [map_sub,map_zsmul,ha,zsmul_eq_mul]; simp
    have e := hk _ hzero
    rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,sub_eq_zero,mul_comm] at e
    exact e
  obtain ⟨b,hb⟩ := hg 1
  have hu := (h b).symm.trans hb
  exact ⟨⟨g a,f b,hu,(mul_comm _ _).trans hu⟩,h⟩

namespace Chart

variable {X : Type} [TopologicalSpace X] {c b a : Chart X}

theorem exists_weight (c : Chart X) :
    ∃ w : Weight 5 (X × X), ∀ z : cycles 5 (off X) c.sq, w z.val = c.number z := by
  let d := cycles 5 (off X) c.sq
  exact extend_rat d.subtype ((Int.castAddHom ℚ).comp c.number)
    (fun z hz => by rw [show z = 0 from Subtype.ext hz,map_zero])

def weight (c : Chart X) : Weight 5 (X × X) := (exists_weight c).choose

lemma weight_val (z : cycles 5 (off X) c.sq) : c.weight z.val = c.number z :=
  (exists_weight c).choose_spec z

lemma weight_valid (c : Chart X) : Valid (off X) c.sq c.weight := by
  intro z hz
  let w : cycles 5 (off X) c.sq := ⟨z,bounds_cycles hz⟩
  change c.weight w.val = 0
  rw [weight_val,(number_zero w).mpr hz,Int.cast_zero]

lemma weight_small (h : b.U ⊆ c.U) :
    ∃ z ∈ cycles 5 (off X) b.sq, c.weight z = 1 := by
  obtain ⟨z,hz⟩ := number_small h 1
  exact ⟨z.val,z.property,(weight_val
    (⟨z.val,cycles_mono (square_mono h) z.property⟩ : cycles 5 (off X) c.sq)).trans
      (by rw [hz,Int.cast_one])⟩

lemma weight_sign (h : b.U ⊆ c.U) :
    ∃ s : ℤˣ, ∀ z ∈ cycles 5 (off X) b.sq, c.weight z = (s : ℤ) • b.weight z := by
  let j : cycles 5 (off X) b.sq →+ cycles 5 (off X) c.sq :=
    AddSubgroup.inclusion (cycles_mono (square_mono h))
  obtain ⟨s,hs⟩ := sign_of_surjective b.number (c.number.comp j) (index_surjective b.projection)
    (fun k => number_small h k) (fun z hz =>
      (number_zero (j z)).mpr (bounds_mono (square_mono h) ((number_zero z).mp hz)))
  refine ⟨s,fun z hz => ?_⟩
  let y : cycles 5 (off X) b.sq := ⟨z,hz⟩
  change c.weight (j y).val = (s : ℤ) • b.weight y.val
  rw [weight_val,weight_val,zsmul_eq_mul,← Int.cast_mul]
  exact congrArg Int.cast (hs y)

def Matches (b c : Chart X) (x : X) (s : ℤˣ) : Prop :=
  ∃ W ∈ 𝓝 x, ∀ z ∈ cycles 5 (off X) (W ×ˢ W), c.weight z = (s : ℤ) • b.weight z

variable {x : X} {s t : ℤˣ}

lemma Matches.symm (h : Matches b c x s) : Matches c b x s := by
  obtain ⟨W,hW,hw⟩ := h
  refine ⟨W,hW,fun z hz => ?_⟩
  rw [hw z hz,← mul_smul,← Units.val_mul,Int.units_mul_self,Units.val_one,one_smul]

lemma Matches.trans (h : Matches a b x s) (k : Matches b c x t) : Matches a c x (s*t) := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨W,hW,hw⟩ := k
  refine ⟨V ∩ W,inter_mem hV hW,fun z hz => ?_⟩
  rw [hw z (cycles_mono (Set.prod_mono inter_subset_right inter_subset_right) hz),
    hv z (cycles_mono (Set.prod_mono inter_subset_left inter_subset_left) hz),
    ← mul_smul,mul_comm,Units.val_mul]

variable [ChartedSpace Model X]

lemma Matches.unique (hx : x ∈ b.U) (h : Matches b c x s) (k : Matches b c x t) : s = t := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨W,hW,hw⟩ := k
  obtain ⟨d,_,hd⟩ := small (inter_mem (inter_mem hV hW) (b.isOpen.mem_nhds hx))
  obtain ⟨z,hz,he⟩ := weight_small (hd.trans inter_subset_right)
  have hv' : d.U ⊆ V := hd.trans (inter_subset_left.trans inter_subset_left)
  have hw' : d.U ⊆ W := hd.trans (inter_subset_left.trans inter_subset_right)
  have eq := (hv z (cycles_mono (Set.prod_mono hv' hv') hz)).symm.trans
    (hw z (cycles_mono (Set.prod_mono hw' hw') hz))
  rw [he,zsmul_eq_mul,zsmul_eq_mul,mul_one,mul_one] at eq
  exact Units.ext (Int.cast_injective (α := ℚ) eq)

lemma match_exists (hx : x ∈ b.U) (hy : x ∈ c.U) : ∃ s, Matches b c x s := by
  obtain ⟨d,hd,hs⟩ := small (inter_mem (b.isOpen.mem_nhds hx) (c.isOpen.mem_nhds hy))
  obtain ⟨s,h⟩ := weight_sign (hs.trans inter_subset_left)
  obtain ⟨t,k⟩ := weight_sign (hs.trans inter_subset_right)
  have h' : Matches d b x s := ⟨d.U,d.isOpen.mem_nhds hd,h⟩
  have k' : Matches d c x t := ⟨d.U,d.isOpen.mem_nhds hd,k⟩
  exact ⟨s*t,h'.symm.trans k'⟩

open scoped Classical in
def sign (b c : Chart X) (x : X) : ℤˣ :=
  if h : x ∈ b.U ∩ c.U then (match_exists h.1 h.2).choose else 1

lemma sign_spec (hx : x ∈ b.U) (hy : x ∈ c.U) : Matches b c x (sign b c x) := by
  rw [sign,dite_eq_left (show x ∈ b.U ∩ c.U from ⟨hx,hy⟩)]
  exact (match_exists hx hy).choose_spec

lemma sign_continuous (b c : Chart X) : ContinuousOn (sign b c) (b.U ∩ c.U) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := sign b c x)).congr_of_eventuallyEq
  obtain ⟨W,hW,hw⟩ := sign_spec hx.1 hx.2
  filter_upwards [(b.isOpen.inter c.isOpen).mem_nhds hx,mem_interior_iff_mem_nhds.mpr hW |>
    isOpen_interior.mem_nhds] with y hy hy'
  exact (sign_spec hy.1 hy.2).unique hy.1 ⟨W,mem_interior_iff_mem_nhds.mp hy',hw⟩

lemma sign_mul (hx : x ∈ a.U) (hy : x ∈ b.U) (hz : x ∈ c.U) :
    sign a b x * sign b c x = sign a c x :=
  ((sign_spec hx hy).trans (sign_spec hy hz)).unique hx (sign_spec hx hz)

theorem covers (x : X) : ∃ c : Chart X, x ∈ c.U := by
  obtain ⟨c,hc,_⟩ := small (univ_mem (f := 𝓝 x))
  exact ⟨c,hc⟩

def Oriented (s : Chart X → ℤˣ) : Prop :=
  ∀ b c x, x ∈ b.U → x ∈ c.U → sign b c x * s c = s b

theorem orient [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    ∃ s : Chart X → ℤˣ, Oriented s := by
  obtain ⟨s,hs,he⟩ := VK.discrete_trivial (X := X) U isOpen covers sign sign_continuous
    (fun _ _ _ _ hx hy hz => sign_mul hx hy hz)
  let x (c : Chart X) := (c.e.symm 0).val
  refine ⟨fun c => s c (x c),?_⟩
  intro b c y hb hc
  change sign b c y * s c (x c) = s b (x b)
  rw [c.connected.constant (hs c) (c.e.symm 0).property hc,
    b.connected.constant (hs b) (b.e.symm 0).property hb,he b c y hb hc]

end Chart
end TwoLink.External.Diag
