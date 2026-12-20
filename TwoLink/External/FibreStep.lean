module

public import TwoLink.External.FibreInitial
public import TwoLink.External.FibreResult

/-!
# Iterating surgery on a meridian fibre

The angular chart may be changed by a single turn. Every step preserves
the other three-dimensional domains exactly. In particular previously
obtained ball parametrizations and the connectedness of any untreated
components survive the later steps.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Meridian.Trace.Family

open Function Set

variable {m : ℕ} {L : TwoLink m} {M : Trace L} (F : Family M) (i : Fin m)

def SameAway (G : Family M) : Prop := ∀ j, j ≠ i → G.B j = F.B j

theorem realize (P : (F.B i).Site) (ha : (F.A i).Admissible P) :
    ∃ G : Family M, G.B i = P.result ∧ F.SameAway i G := by
  obtain ⟨J,h⟩ := ha
  let B' := update F.B i P.result
  have hs : ∀ j, (J.state h).Sheet j (B' j) := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [show B' i = P.result from update_self _ _ _]
      exact J.sheet h
    rw [show B' j = F.B j from update_of_ne hj _ _]
    exact J.other h (F.A j) hj
  exact ⟨⟨J.state h,J.regular h F.regular,B',hs⟩,update_self _ _ _,
    fun _ hj => update_of_ne hj _ _⟩

theorem surgery (P : (F.B i).Site) :
    ∃ G : Family M, (G.B i = P.result ∨ G.B i = P.twisted.result) ∧ F.SameAway i G := by
  rcases (F.A i).admissible_or_twisted F.regular P with h|h
  · obtain ⟨G,he,ha⟩ := F.realize i P h
    exact ⟨G,Or.inl he,ha⟩
  obtain ⟨G,he,ha⟩ := F.realize i P.twisted h
  exact ⟨G,Or.inr he,ha⟩

def Reduces : Prop := ∃ G : Family M, Nonempty (G.B i).Ball ∧ F.SameAway i G

lemma done (h : Nonempty (F.B i).Ball) : F.Reduces i := ⟨F,h,fun _ _ => rfl⟩

lemma back {G : Family M} (he : F.SameAway i G) (h : G.Reduces i) : F.Reduces i := by
  obtain ⟨T,ht,ha⟩ := h
  exact ⟨T,ht,fun j hj => (ha j hj).trans (he j hj)⟩

lemma reduce_at (P : (F.B i).Site) (ha : (F.A i).Admissible P)
    (h : ∀ G : Family M, G.B i = P.result → G.Reduces i) : F.Reduces i := by
  obtain ⟨G,he,hg⟩ := F.realize i P ha
  exact F.back i hg (h G he)

lemma reduce_either (P : (F.B i).Site)
    (h₀ : ∀ G : Family M, G.B i = P.result → G.Reduces i)
    (h₁ : ∀ G : Family M, G.B i = P.twisted.result → G.Reduces i) :
    F.Reduces i := by
  obtain ⟨G,he,hg⟩ := F.surgery i P
  exact F.back i hg (he.elim (h₀ G) (h₁ G))

def AllConnected : Prop := ∀ j, PathConnectedSpace (F.B j).K

theorem reduce_finite (h : ∀ (G : Family M) (j : Fin m), PathConnectedSpace (G.B j).K →
      G.Reduces j) (J : Finset (Fin m)) (hc : ∀ j ∈ J, PathConnectedSpace (F.B j).K) :
    ∃ G : Family M, (∀ j ∈ J, Nonempty (G.B j).Ball) ∧ ∀ j ∉ J, G.B j = F.B j := by
  induction J using Finset.induction_on generalizing F with
  | empty => exact ⟨F,by simp,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨G,hj',hg⟩ := h F j (hc _ (Finset.mem_insert_self _ _))
    have hk : ∀ k ∈ J, PathConnectedSpace (G.B k).K := by
      intro k hk
      have hn : k ≠ j := by rintro rfl; exact hj hk
      rw [hg k hn]
      exact hc k (Finset.mem_insert_of_mem hk)
    obtain ⟨T,ht,he⟩ := ih G hk
    refine ⟨T,?_,?_⟩
    · intro k hk'
      rcases Finset.mem_insert.mp hk' with rfl|hm
      · rw [he _ hj];exact hj'
      exact ht k hm
    intro k hk'
    have hn := not_or.mp (mt Finset.mem_insert.mpr hk')
    exact (he k hn.2).trans (hg k hn.1)

theorem initial (hc : F.AllConnected)
    (h : ∀ (G : Family M) (j : Fin m), PathConnectedSpace (G.B j).K → G.Reduces j) :
    Nonempty (InitialFilling L) := by
  obtain ⟨G,hg,_⟩ := F.reduce_finite h Finset.univ (fun j _ => hc j)
  exact G.S.balls G.A fun j => (hg j (Finset.mem_univ _)).some

end TwoLink.External.Meridian.Trace.Family
