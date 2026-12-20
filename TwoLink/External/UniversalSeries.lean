module

public import TwoLink.ParafreeProof.Inputs
public import Mathlib.Algebra.Group.Submonoid.Pointwise

/-!
# Ordered group series

For a bi-ordered group G, formal series over K with well-ordered support
form a division ring. The exponent group can be noncommutative.
-/

@[expose] public section
noncomputable section
namespace TwoLink.Algebra.Published.OrderedSeries

open scoped Classical
open Function Set

variable {G K : Type} [Group G] [LinearOrder G] [DivisionRing K]
  [MulLeftMono G] [MulRightMono G]

def space (G K : Type) [LinearOrder G] [DivisionRing K] : AddSubgroup (G → K) where
  carrier := {f | (support f).IsPWO}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (Set.IsPWO.union hx hy).mono (support_add x y)
  neg_mem' {x} hx := by simpa only [Set.mem_ofPred_eq,support_neg] using hx

abbrev Series (G K : Type) [LinearOrder G] [DivisionRing K] := ↥(space G K)

omit [Group G] [MulLeftMono G] [MulRightMono G] in
lemma ordered (x : Series G K) : (support x.val).IsPWO := x.property

omit [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] in
lemma finite_fiber {ι : Type} [Preorder ι] {S : Set ι} (hs : S.IsPWO)
    (f : ι → G) (h : ∀ x y : ι, x ≤ y → f x = f y → x = y) (a : G) :
    {x | x ∈ S ∧ f x = a}.Finite := by
  by_contra! hn
  let e := hn.natEmbedding _
  obtain ⟨i,j,hij,hle⟩ := hs (fun n => ⟨(e n).val,(e n).property.1⟩)
  exact hij.ne (e.injective (Subtype.ext
    (h _ _ hle ((e i).property.2.trans (e j).property.2.symm))))

lemma equal_pair (x y : G × G) (h : x ≤ y) (he : x.1 * x.2 = y.1 * y.2) : x = y := by
  have h₁ := h.1.eq_of_not_lt fun hl => (mul_lt_mul_of_lt_of_le hl h.2).ne he
  exact Prod.ext h₁ (mul_left_cancel (h₁ ▸ he))

lemma finite (x y : Series G K) (a : G) :
    HasFiniteSupport (fun b => x.val b * y.val (b⁻¹ * a)) := by
  have h := finite_fiber ((ordered x).prod (ordered y)) (fun b => b.1 * b.2) equal_pair a
  apply (h.image Prod.fst).subset
  intro b hb
  exact ⟨(b,b⁻¹*a),⟨⟨left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩,mul_inv_cancel_left _ _⟩,rfl⟩

instance : Mul (Series G K) where
  mul x y := ⟨fun a => ∑ᶠ b, x.val b * y.val (b⁻¹ * a),by
    have hp := ((ordered x).prod (ordered y)).image_of_monotone
      (f := fun b => b.1 * b.2) fun _ _ h => mul_le_mul' h.1 h.2
    apply hp.mono
    intro a ha
    by_contra hn
    apply ha
    apply finsum_eq_zero_of_forall_eq_zero
    intro b
    by_contra hb
    exact hn ⟨(b,b⁻¹*a),⟨left_ne_zero_of_mul hb,right_ne_zero_of_mul hb⟩,mul_inv_cancel_left _ _⟩⟩

lemma coeff_mul (x y : Series G K) (a : G) :
    (x*y).val a = ∑ᶠ b, x.val b * y.val (b⁻¹ * a) := rfl

lemma coeff_mul' (x y : Series G K) (a : G) :
    (x*y).val a = ∑ᶠ c, x.val (a * c⁻¹) * y.val c := by
  rw [coeff_mul,← finsum_comp_equiv ((Equiv.inv G).trans (Equiv.mulLeft a))]
  simp [mul_assoc]

omit [Group G] [MulLeftMono G] [MulRightMono G] in
lemma swap (f : G → G → K) (h : HasFiniteSupport (Function.uncurry f)) :
    (∑ᶠ a, ∑ᶠ c, f a c) = ∑ᶠ c, ∑ᶠ a, f a c := by
  let A := (h.image Prod.fst).toFinset
  let C := (h.image Prod.snd).toFinset
  have ha (a c : G) (hn : f a c ≠ 0) : a ∈ A :=
    Set.Finite.mem_toFinset _ |>.mpr ⟨(a,c),hn,rfl⟩
  have hc (a c : G) (hn : f a c ≠ 0) : c ∈ C :=
    Set.Finite.mem_toFinset _ |>.mpr ⟨(a,c),hn,rfl⟩
  have left : support (fun a => ∑ᶠ c, f a c) ⊆ ↑A := by
    intro a hne
    by_contra he
    exact hne (finsum_eq_zero_of_forall_eq_zero fun c => by_contra fun e => he (ha a c e))
  have right : support (fun c => ∑ᶠ a, f a c) ⊆ ↑C := by
    intro c hne
    by_contra he
    exact hne (finsum_eq_zero_of_forall_eq_zero fun a => by_contra fun e => he (hc a c e))
  rw [finsum_eq_sum_of_support_subset _ left,finsum_eq_sum_of_support_subset _ right]
  simp_rw [show ∀ a, (∑ᶠ c, f a c) = ∑ c ∈ C, f a c from fun a =>
    finsum_eq_sum_of_support_subset _ fun c hne => hc a c hne,
    show ∀ c, (∑ᶠ a, f a c) = ∑ a ∈ A, f a c from fun c =>
    finsum_eq_sum_of_support_subset _ fun a hne => ha a c hne]
  exact Finset.sum_comm

lemma assoc (x y z : Series G K) : x*y*z = x*(y*z) := by
  apply Subtype.ext
  funext t
  rw [coeff_mul',coeff_mul x (y*z)]
  simp_rw [coeff_mul x y,coeff_mul' y z,finsum_mul,mul_finsum,mul_assoc]
  symm
  apply swap
  have h := finite_fiber ((ordered x).prod ((ordered y).prod (ordered z)))
    (fun a => a.1 * (a.2.1 * a.2.2)) (by
      intro a b he eq
      have hu := equal_pair (a.1,a.2.1 * a.2.2) (b.1,b.2.1 * b.2.2)
        ⟨he.1,mul_le_mul' he.2.1 he.2.2⟩ eq
      rw [Prod.mk.injEq] at hu
      exact Prod.ext hu.1 (equal_pair _ _ he.2 hu.2)) t
  apply (h.image (fun u => (u.1,u.2.2))).subset
  rintro ⟨a,c⟩ hn
  change x.val a * (y.val (a⁻¹ * (t*c⁻¹)) * z.val c) ≠ 0 at hn
  have h' := right_ne_zero_of_mul hn
  exact ⟨(a,a⁻¹ * (t*c⁻¹),c),⟨⟨left_ne_zero_of_mul hn,left_ne_zero_of_mul h',
    right_ne_zero_of_mul h'⟩,by simp [mul_assoc]⟩,rfl⟩

def mon (a : G) (c : K) : Series G K :=
  ⟨Pi.single a c,by
    apply (Set.isPWO_singleton (a := a)).mono
    intro b hb
    by_contra h
    apply hb
    simp [show b ≠ a from h]⟩

instance : One (Series G K) := ⟨mon 1 1⟩

omit [Group G] [MulLeftMono G] [MulRightMono G] in
lemma coeff_mon (a : G) (c : K) (b : G) :
    (mon a c).val b = if b = a then c else 0 := Pi.single_apply _ _ _

lemma coeff_mon_mul (a : G) (c : K) (y : Series G K) (t : G) :
    (mon a c * y).val t = c * y.val (a⁻¹*t) := by
  rw [coeff_mul,finsum_eq_single _ a (fun b h => by simp [coeff_mon,h])]
  simp [coeff_mon]

lemma coeff_mul_mon (x : Series G K) (a : G) (c : K) (t : G) :
    (x * mon a c).val t = x.val (t*a⁻¹) * c := by
  rw [coeff_mul',finsum_eq_single _ a (fun b h => by simp [coeff_mon,h])]
  simp [coeff_mon]

instance : Ring (Series G K) where
  mul_assoc := assoc
  one_mul x := Subtype.ext (funext fun a => by
    change (mon 1 1 * x).val a = _
    simp [coeff_mon_mul])
  mul_one x := Subtype.ext (funext fun a => by
    change (x * mon 1 1).val a = _
    simp [coeff_mul_mon])
  zero_mul x := Subtype.ext (funext fun a => by
    change (∑ᶠ b, (0:K) * x.val (b⁻¹*a)) = 0
    simp)
  mul_zero x := Subtype.ext (funext fun a => by
    change (∑ᶠ b, x.val b * (0:K)) = 0
    simp)
  left_distrib x y z := Subtype.ext (funext fun a => by
    change (∑ᶠ b, x.val b * (y.val (b⁻¹*a) + z.val (b⁻¹*a))) = _
    simp only [mul_add]
    exact finsum_add_distrib (finite x y a) (finite x z a))
  right_distrib x y z := Subtype.ext (funext fun a => by
    change (∑ᶠ b, (x.val b + y.val b) * z.val (b⁻¹*a)) = _
    simp only [add_mul]
    exact finsum_add_distrib (finite x z a) (finite y z a))

lemma mon_mul_mon (a b : G) (c d : K) : mon a c * mon b d = mon (a*b) (c*d) := by
  apply Subtype.ext
  funext t
  simp only [coeff_mon_mul,coeff_mon,inv_mul_eq_iff_eq_mul,mul_ite,mul_zero]

lemma positive_closure {s : Set G} (hs : s.IsPWO) (h : ∀ x ∈ s, 1 ≤ x) :
    IsPWO (Submonoid.closure s : Set G) := by
  rw [Submonoid.closure_eq_image_prod]
  refine (hs.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)).image_of_monotone_on ?_
  exact fun _ _ _ hv hl => hl.prod_le_prod fun a ha => h a (hv a ha)

/-- Solve the geometric series equation on the submonoid generated
by the support. All coefficient dependencies are strictly earlier. -/
lemma geometric (x : Series G K) (hx : ∀ a ∈ support x.val, 1 < a) :
    ∃ y : Series G K, (1-x) * y = 1 := by
  let S := Submonoid.closure (support x.val)
  have hs : IsPWO (S : Set G) := positive_closure (ordered x) fun a ha => (hx a ha).le
  have hw : WellFounded (fun a b : S => a.val < b.val) := hs.isWF
  let F (a : S) (prev : (b : S) → b.val < a.val → K) : K :=
    (1 : Series G K).val a.val + ∑ᶠ b : G, x.val b *
      (if h : b⁻¹ * a.val ∈ S ∧ b⁻¹ * a.val < a.val then prev ⟨_,h.1⟩ h.2 else 0)
  let f : S → K := hw.fix (C := fun _ => K) F
  let y : Series G K := ⟨fun a => if h : a ∈ S then f ⟨a,h⟩ else 0,by
    apply hs.mono
    intro a ha
    by_contra hn
    exact ha (dite_eq_right hn)⟩
  refine ⟨y,?_⟩
  rw [sub_mul,one_mul,sub_eq_iff_eq_add]
  apply Subtype.ext
  funext a
  change (if h : a ∈ S then f ⟨a,h⟩ else 0) = (1 : Series G K).val a + (x * y).val a
  rw [coeff_mul]
  by_cases ha : a ∈ S
  · rw [dite_eq_left ha,show f ⟨a,ha⟩ = F ⟨a,ha⟩ (fun b _ => f b) from hw.fix_eq F _]
    apply congrArg ((1 : Series G K).val a + ·)
    apply finsum_congr
    intro b
    by_cases hb : x.val b = 0
    · simp [hb]
    have lt : b⁻¹ * a < a := inv_mul_lt_iff_lt_mul.mpr
      (by simpa using mul_lt_mul_left (hx b hb) a)
    by_cases h : b⁻¹ * a ∈ S
    · simp [lt,h,y]
    · simp [h,y]
  · have h1 : a ≠ 1 := by rintro rfl; exact ha S.one_mem
    rw [dite_eq_right ha,show (1 : Series G K).val a = 0 from (coeff_mon _ _ _).trans (ite_eq_right h1),zero_add]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro b
    by_cases hb : x.val b = 0
    · simp [hb]
    have hn : b⁻¹ * a ∉ S := fun e =>
      ha (by simpa using S.mul_mem (Submonoid.subset_closure (s := support x.val) hb) e)
    simp [y,hn]

lemma inv_exists (x : Series G K) (hx : x ≠ 0) : ∃ y, x*y = 1 := by
  have hne : (support x.val).Nonempty :=
    support_nonempty_iff.mpr (fun h => hx (Subtype.ext h))
  let a := (ordered x).isWF.min hne
  have ha : x.val a ≠ 0 := (ordered x).isWF.min_mem hne
  let u := mon a⁻¹ (x.val a)⁻¹
  have pos : ∀ b ∈ support (1-u*x).val, 1 < b := by
    intro b hb
    change (1 : Series G K).val b - (u*x).val b ≠ 0 at hb
    rw [coeff_mon_mul,inv_inv] at hb
    rcases lt_trichotomy b 1 with hl|rfl|hr
    · have hz : x.val (a*b) = 0 := by
        by_contra hn
        have le : a ≤ a*b := (ordered x).isWF.min_le hne hn
        exact (not_lt_of_ge le) (by simpa using mul_lt_mul_right hl a)
      exact False.elim (hb (by rw [show (1 : Series G K).val b = 0 from (coeff_mon _ _ _).trans (ite_eq_right hl.ne),hz,
          mul_zero,sub_zero]))
    · exact False.elim (hb (by rw [mul_one,inv_mul_cancel₀ ha]
                               exact sub_eq_zero.mpr (ite_eq_left rfl)))
    · exact hr
  obtain ⟨y,hy⟩ := geometric _ pos
  rw [sub_sub_cancel,mul_assoc] at hy
  refine ⟨y * u,?_⟩
  have hu : mon a (x.val a) * u = 1 := by
    simp [u,mon_mul_mon,mul_inv_cancel₀ ha]
    rfl
  rw [← mul_assoc,show x*y = mon a (x.val a) by
    rw [← one_mul (x*y),← hu,mul_assoc,hy,mul_one],hu]

instance : Nontrivial (Series G K) := ⟨1,0,by
  intro e
  have h := congrFun (congrArg Subtype.val e) 1
  exact one_ne_zero ((show (1 : Series G K).val 1 = 1 from ite_eq_left rfl).symm.trans h)⟩

instance : DivisionRing (Series G K) where
  inv x := if h : x = 0 then 0 else (inv_exists x h).choose
  mul_inv_cancel x hx := by
    change x * (if h : x = 0 then 0 else (inv_exists x h).choose) = 1
    rw [dite_eq_right hx]
    exact (inv_exists x hx).choose_spec
  inv_zero := dite_eq_left rfl
  nnqsmul := _
  qsmul := _

/-- Subgroup support is preserved by inversion. The projection of an inverse
onto a subgroup containing the original support is still a right inverse. -/
lemma inverse_support (B : Subgroup G) (x : Series G K)
    (hx : support x.val ⊆ B) : support x⁻¹.val ⊆ B := by
  by_cases hz : x = 0
  · rw [hz,inv_zero]
    exact fun _ h => (h rfl).elim
  let y : Series G K := ⟨fun a => if a ∈ B then x⁻¹.val a else 0,by
    apply (ordered x⁻¹).mono
    intro a ha
    by_contra hn
    apply ha
    simp [show x⁻¹.val a = 0 from not_not.mp hn]⟩
  have hy : x*y = x*x⁻¹ := by
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ B
    · rw [coeff_mul,coeff_mul]
      apply finsum_congr
      intro b
      by_cases hb : x.val b = 0
      · simp [hb]
      · simp [y,B.mul_mem (B.inv_mem (hx hb)) ht]
    · rw [mul_inv_cancel₀ hz,show (1 : Series G K).val t = 0 from
        (coeff_mon _ _ _).trans (ite_eq_right (show t ≠ 1 by rintro rfl; exact ht B.one_mem))]
      apply finsum_eq_zero_of_forall_eq_zero
      intro b
      by_cases hb : x.val b = 0
      · simp [hb]
      have hn : b⁻¹ * t ∉ B := fun h => ht (by simpa using B.mul_mem (hx hb) h)
      simp [y,hn]
  rw [← mul_left_cancel₀ hz hy]
  intro a ha
  by_contra hn
  exact ha (ite_eq_right hn)

def supported (B : Subgroup G) : Subfield (Series G K) where
  carrier := {x | support x.val ⊆ B}
  zero_mem' := fun _ h => (h rfl).elim
  one_mem' := by
    intro t ht
    by_contra h
    apply ht
    exact (coeff_mon _ _ _).trans (ite_eq_right (show t ≠ 1 by rintro rfl; exact h B.one_mem))
  add_mem' {x y} hx hy := (support_add _ _).trans (Set.union_subset hx hy)
  neg_mem' {x} hx := by
    change support (-x.val) ⊆ B
    rwa [support_neg]
  inv_mem' := inverse_support B
  mul_mem' {x y} hx hy := by
    intro t ht
    by_contra h
    apply ht
    apply finsum_eq_zero_of_forall_eq_zero
    intro b
    by_contra hn
    have e := B.mul_mem (hx (left_ne_zero_of_mul hn)) (hy (right_ne_zero_of_mul hn))
    exact h (by simpa using e)

variable (p : ℕ) [Fact p.Prime]

def ambient : Realization p G (Series G (ZMod p)) where
  k := {
    toFun := mon 1
    map_one' := rfl
    map_zero' := Subtype.ext (funext fun a => by simp [coeff_mon])
    map_mul' := fun x y => by simp [mon_mul_mon]
    map_add' := fun x y => Subtype.ext (funext fun a => by
      change (mon 1 (x+y)).val a = (mon 1 x).val a + (mon 1 y).val a
      by_cases ha : a = 1 <;> simp [coeff_mon,ha])
  }
  ρ := {
    toFun := fun g => mon g 1
    map_one' := rfl
    map_mul' := fun x y => by simp [mon_mul_mon]
  }
  commute c g := by
    change mon 1 c * mon g 1 = mon g 1 * mon 1 c
    simp [mon_mul_mon]

abbrev fieldOf (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] :=
  (ambient (G := G) p).divClosure ⊤

def realized : Realization p G (fieldOf p G) where
  k := (ambient p).k.codRestrict _ fun c =>
    Subfield.subset_closure (Or.inl ⟨c,rfl⟩)
  ρ := (ambient p).ρ.codRestrict _ fun g =>
    Subfield.subset_closure (Or.inr ⟨g,Subgroup.mem_top _,rfl⟩)
  commute c g := Subtype.ext ((ambient p).commute c g)

lemma generated : (realized (G := G) p).divClosure ⊤ = ⊤ := by
  have h : fieldOf p G ≤ Subfield.map (fieldOf p G).subtype
      ((realized (G := G) p).divClosure ⊤) := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨c,rfl⟩ | ⟨g,hg,rfl⟩)
    · exact ⟨(realized p).k c,Subfield.subset_closure (Or.inl ⟨c,rfl⟩),rfl⟩
    · exact ⟨(realized p).ρ g,Subfield.subset_closure (Or.inr ⟨g,hg,rfl⟩),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨z,hz,he⟩ := Subfield.mem_map.mp (h x.property)
  exact (Subtype.ext he : z = x) ▸ hz

lemma subgroup_support (B : Subgroup G) {x : fieldOf p G}
    (hx : x ∈ (realized p).divClosure B) : support x.val.val ⊆ B := by
  have h : (realized (G := G) p).divClosure B ≤
      Subfield.comap (fieldOf p G).subtype (supported B) := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨c,rfl⟩ | ⟨g,hg,rfl⟩)
    · intro t ht
      by_contra hn
      exact ht ((coeff_mon 1 c t).trans (ite_eq_right
        (show t ≠ 1 by rintro rfl; exact hn B.one_mem)))
    · intro t ht
      by_contra hn
      exact ht ((coeff_mon g 1 t).trans (ite_eq_right
        (show t ≠ g by rintro rfl; exact hn hg)))
  exact h hx

/-- Distinct right cosets give disjoint supports after right translation.
Taking the coefficient at `t * g i` singles out the coefficient at `t`
in the i-th summand. -/
theorem linnell : (realized (G := G) p).Linnell := by
  refine ⟨generated p,?_⟩
  intro B n g x hg hx he i
  let eval := (space G (ZMod p)).subtype.comp (fieldOf p G).subtype.toAddMonoidHom
  have h := congrArg eval he
  rw [map_sum,map_zero] at h
  apply Subtype.ext
  apply Subtype.ext
  funext t
  change (x i).val.val t = 0
  by_cases ht : t ∈ B
  · have hh := congrFun h (t * g i)
    rw [Finset.sum_apply,Finset.sum_eq_single i] at hh
    · change ((x i).val * mon (g i) 1).val (t * g i) = 0 at hh
      simpa [coeff_mul_mon] using hh
    · intro j _ hn
      change ((x j).val * mon (g j) 1).val (t * g i) = 0
      rw [coeff_mul_mon,mul_one,mul_assoc]
      by_contra hz
      have hb := B.mul_mem (B.inv_mem ht) (subgroup_support p B (hx j) hz)
      exact hn (hg i j (by simpa using hb)).symm
    · simp
  · by_contra hn
    exact ht (subgroup_support p B (hx i) hn)

theorem existence : ∃ (D : Type) (_ : DivisionRing D) (r : Realization p G D), r.Linnell :=
  ⟨fieldOf p G,inferInstance,realized p,linnell p⟩

end TwoLink.Algebra.Published.OrderedSeries
