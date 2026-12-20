module

public import TwoLink.External.MilnorMap

/-!
# Interleaving charts from two classifying maps

Use the even rows for one cover and the odd rows for a second cover.
On the cylinder the weights can be interpolated while keeping the
transport rule on each row. This gives a homotopy on the orbit space.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.Milnor.Rows

open Set Filter Topology
open scoped unitInterval Classical

variable {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group P]
  {T S : VK.Transport X P}

def Supported (R : Rows T) (b : ℕ) : Prop := ∀ n, n % 2 ≠ b → ∀ x, R.w n x = 0

def place (R : Rows T) (b : ℕ) (hb : b < 2) : Rows T where
  w n := if n % 2 = b then R.w (n / 2) else .const _ 0
  label n := R.label (n / 2)
  cover x := by
    obtain ⟨n,hn⟩ := R.cover x
    exact ⟨2*n+b,by simpa [show (2*n+b)%2 = b by omega,show (2*n+b)/2 = n by omega]⟩
  parallel := by
    intro n x y p hp
    apply R.parallel
    intro t
    specialize hp t
    split at hp
    · exact hp
    · simp at hp

theorem placed (R : Rows T) (b : ℕ) (hb : b < 2) : (R.place b hb).Supported b := by
  intro n hn x
  simp [place,hn]

theorem Supported.pull {R : Rows T} {b : ℕ} (hR : R.Supported b) (f : C(Y,X)) :
    (R.pull f).Supported b := fun n hn y => hR n hn (f y)

def interpolate (A B : Rows T) (ha : A.Supported 0) (hb : B.Supported 1) :
    Rows (T.pull (ContinuousMap.snd : C(I × X,X))) where
  w n := if n % 2 = 0 then
    ⟨fun z => (1-z.1.val) * A.w n z.2,by fun_prop⟩
    else ⟨fun z => z.1.val * B.w n z.2,by fun_prop⟩
  label n z := if n % 2 = 0 then A.label n z.2 else B.label n z.2
  cover := by
    rintro ⟨t,x⟩
    by_cases ht : t.val = 0
    · obtain ⟨n,hn⟩ := A.cover x
      have he : n % 2 = 0 := by_contra fun he => hn (ha n he x)
      exact ⟨n,by simp [he,ht,hn]⟩
    obtain ⟨n,hn⟩ := B.cover x
    have he : n % 2 ≠ 0 := fun he => hn (hb n (by omega) x)
    exact ⟨n,by simp [he,ht,hn]⟩
  parallel := by
    intro n x y p hp
    by_cases he : n % 2 = 0
    · simp only [he,ite_true] at hp ⊢
      exact A.parallel n (p.map continuous_snd) fun t => right_ne_zero_of_mul (hp t)
    simp only [he,ite_false] at hp ⊢
    exact B.parallel n (p.map continuous_snd) fun t => right_ne_zero_of_mul (hp t)

theorem interpolate_start (A B : Rows T) (ha : A.Supported 0) (hb : B.Supported 1)
    (x : X) : (interpolate A B ha hb).point (0,x) = A.point x := by
  apply Subtype.ext
  funext n g
  by_cases h : n % 2 = 0
  · simp [point,interpolate,h]
  simp [point,interpolate,h,ha n h x]

theorem interpolate_end (A B : Rows T) (ha : A.Supported 0) (hb : B.Supported 1)
    (x : X) : (interpolate A B ha hb).point (1,x) = B.point x := by
  apply Subtype.ext
  funext n g
  by_cases h : n % 2 = 0
  · simp [point,interpolate,h,hb n (by omega) x]
  simp [point,interpolate,h]

theorem homotopic [LocallyPathConnectedSpace X] (A B : Rows T)
    (ha : A.Supported 0) (hb : B.Supported 1) : A.classify.Homotopic B.classify := by
  have := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  exact ⟨⟨(interpolate A B ha hb).classify,
    fun x => congrArg proj (interpolate_start A B ha hb x),
    fun x => congrArg proj (interpolate_end A B ha hb x)⟩⟩

end TwoLink.External.Milnor.Rows
