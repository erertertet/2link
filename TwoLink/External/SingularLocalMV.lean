module

public import TwoLink.External.DiagSplit

/-!
# Relative Mayer–Vietoris for closed supports

Work with chains representing Hₙ(X, X ∖ K), for K a closed subset.
Two compatible relative classes glue on the union. Restriction to
the two parts is injective when the relative homology of the overlap
vanishes in degree n+1. Both statements use simultaneous subdivision
to separate chains supported off the overlap.
-/

@[expose] public section
noncomputable section

namespace TwoLink.Singular.Local

open Set External.Diag

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  {K L : Set X} {a b : Chain n X}

abbrev Cyc (n : ℕ) (K : Set X) := relative Kᶜ n
abbrev Bdy (n : ℕ) (K : Set X) := bounds n Kᶜ univ

lemma whole (a : Chain n X) : Inside univ a := fun _ _ => subset_univ _

lemma bdy_iff : a ∈ Bdy n K ↔ ∃ w, Inside Kᶜ (a - d n w) := by
  rw [mem_bounds]
  exact ⟨fun ⟨_,w,_,h⟩ => ⟨w,h⟩,fun ⟨w,h⟩ => ⟨whole _,w,whole _,h⟩⟩

lemma bdy_cyc : Bdy n K ≤ Cyc n K := fun _ h => (bounds_cycles h).2

lemma bdy_off (ha : Inside Kᶜ a) : a ∈ Bdy n K := bounds_off (whole _) ha

lemma bdy_d (w : Chain (n+1) X) : d n w ∈ Bdy n K := bounds_d (whole _)

lemma cyc_d (w : Chain (n+1) X) : d n w ∈ Cyc n K := bdy_cyc (bdy_d w)

lemma bdy_iter (ha : a ∈ Cyc n K) (t : ℕ) : a - iter n t a ∈ Bdy n K :=
  class_iter ⟨whole _,ha⟩ t

lemma cyc_mono (h : K ⊆ L) : Cyc n L ≤ Cyc n K := by
  intro a ha
  cases n with
  | zero => trivial
  | succ n => exact mem_relative.mpr ((mem_relative.mp ha).mono (compl_subset_compl.mpr h))

lemma bdy_mono (h : K ⊆ L) : Bdy n L ≤ Bdy n K := by
  intro a ha
  obtain ⟨w,hw⟩ := bdy_iff.mp ha
  exact bdy_iff.mpr ⟨w,hw.mono (compl_subset_compl.mpr h)⟩

lemma cyc_union (hk : a ∈ Cyc n K) (hl : a ∈ Cyc n L) : a ∈ Cyc n (K ∪ L) := by
  cases n with
  | zero => trivial
  | succ n =>
    apply mem_relative.mpr
    rw [compl_union]
    exact (mem_relative.mp hk).inter (mem_relative.mp hl)

lemma cyc_congr (ha : a ∈ Cyc n K) (he : a-b ∈ Bdy n K) : b ∈ Cyc n K := by
  convert (Cyc n K).sub_mem ha (bdy_cyc he) using 1
  rw [sub_sub_cancel]

private lemma decompose (hk : IsClosed K) (hl : IsClosed L)
    (he : a ∈ Bdy n (K ∩ L)) :
    ∃ t w p q, Inside Kᶜ p ∧ Inside Lᶜ q ∧ iter n t a - d n w = p + q := by
  obtain ⟨w,hw⟩ := bdy_iff.mp he
  rw [compl_inter] at hw
  obtain ⟨t,p,q,hp,hq,eq⟩ := (split_small hk.isOpen_compl hl.isOpen_compl hw).exists
  rw [map_sub,← d_iter] at eq
  exact ⟨t,_,p,q,hp,hq,eq⟩

theorem glue (hk : IsClosed K) (hl : IsClosed L) (ha : a ∈ Cyc n K)
    (hb : b ∈ Cyc n L) (he : a-b ∈ Bdy n (K ∩ L)) :
    ∃ c, c ∈ Cyc n (K ∪ L) ∧ a-c ∈ Bdy n K ∧ b-c ∈ Bdy n L := by
  obtain ⟨t,w,p,q,hp,hq,h⟩ := decompose hk hl he
  rw [map_sub] at h
  let c := iter n t a - p
  have e : iter n t b - c = -(q + d n w) := by
    unfold c
    rw [show q = iter n t a - iter n t b - d n w - p by rw [h,add_sub_cancel_left]]
    abel
  have u : a-c ∈ Bdy n K := by
    rw [show a-c = a - iter n t a + p by unfold c; abel]
    exact (Bdy n K).add_mem (bdy_iter ha t) (bdy_off hp)
  have v : b-c ∈ Bdy n L := by
    rw [← sub_add_sub_cancel b (iter n t b) c,e]
    exact (Bdy n L).add_mem (bdy_iter hb t)
      ((Bdy n L).neg_mem ((Bdy n L).add_mem (bdy_off hq) (bdy_d _)))
  exact ⟨c,cyc_union (cyc_congr ha u) (cyc_congr hb v),u,v⟩

theorem bdy_union (hk : IsClosed K) (hl : IsClosed L)
    (hv : Cyc (n+1) (K ∩ L) ≤ Bdy (n+1) (K ∩ L))
    (ha : a ∈ Bdy n K) (hb : a ∈ Bdy n L) : a ∈ Bdy n (K ∪ L) := by
  have hc := cyc_union (bdy_cyc ha) (bdy_cyc hb)
  obtain ⟨z,hz⟩ := bdy_iff.mp ha
  obtain ⟨u,hu⟩ := bdy_iff.mp hb
  have hz' : z-u ∈ Cyc (n+1) (K ∩ L) := by
    apply mem_relative.mpr
    rw [compl_inter,map_sub,show d n z - d n u = (a - d n u) - (a - d n z) by abel]
    exact (hu.mono subset_union_right).sub (hz.mono subset_union_left)
  obtain ⟨t,w,p,q,hp,hq,h⟩ := decompose hk hl (hv hz')
  rw [map_sub] at h
  have he := congrArg (d n) h
  rw [map_sub,d_d,sub_zero,map_sub,map_add] at he
  have hi : iter n t a ∈ Bdy n (K ∪ L) := by
    apply bdy_iff.mpr
    refine ⟨iter (n+1) t z - p,?_⟩
    rw [compl_union,map_sub]
    apply Inside.inter
    · rw [sub_sub_eq_add_sub,add_sub_right_comm, d_iter,← map_sub]
      exact (iter_inside hz _).add hp.boundary
    rw [show d n (iter (n+1) t z) - d n p = d n (iter (n+1) t u) + d n q by
      rw [← sub_add_cancel (d n (iter (n+1) t z)) (d n (iter (n+1) t u)),he]; abel]
    rw [← sub_sub,d_iter,← map_sub]
    exact (iter_inside hu _).sub hq.boundary
  rw [← sub_add_cancel a (iter n t a)]
  exact (Bdy n _).add_mem (bdy_iter hc t) hi

end TwoLink.Singular.Local
