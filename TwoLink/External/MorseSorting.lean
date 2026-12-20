module

public import TwoLink.External.MorseSortPairs
public import TwoLink.External.MorseOrderSwap

/-!
# Sorting all critical values of a Morse height

Carry a fixed index label for every critical point through the
successive exchanges. Priorities may distinguish points of equal
index. Each exchange reduces the finite inversion count.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.FibreBody.Height

open scoped Topology ContDiff Manifold
open Set Function Filter Morse Morse.Sort

attribute [local instance] FibreBody.hausdorff FibreBody.manifold FibreBody.countable

variable {B : FibreBody} (H : B.Height)

abbrev events := points 3 H.f B.K

def Label (ι : B.X → ℕ) : Prop :=
  ∀ x ∈ H.events, ∃ N : Normal 3 H.f x, N.index = ι x

def Sorted (ρ : B.X → ℕ) : Prop :=
  ∀ x ∈ H.events, ∀ y ∈ H.events, H.f x < H.f y → ρ x ≤ ρ y

def Priority (ι ρ : B.X → ℕ) : Prop :=
  ∀ x ∈ H.events, ∀ y ∈ H.events, ι x < ι y → ρ x < ρ y

lemma label : ∃ ι, H.Label ι := by
  classical
  let ι (x : B.X) := if hx : x ∈ H.events then (H.normal hx).some.index else 0
  exact ⟨ι,fun x hx => ⟨(H.normal hx).some,by simp [ι,hx]⟩⟩

variable {H} {ι ρ : B.X → ℕ} {x y : B.X}

lemma Label.le (hi : H.Label ι) (hx : x ∈ H.events) : ι x ≤ 3 := by
  obtain ⟨N,hN⟩ := hi _ hx
  rw [← hN]
  exact N.le

lemma Label.retune (hi : H.Label ι) {g : B.X → ℝ} {r : ℝ} (R : Revalue 3 H.f g x r)
    (hn : ∀ y ∈ H.events, y ≠ x → H.f y ≠ r) : (H.retune R hn).Label ι := by
  intro z hz
  have hz' : z ∈ H.events := by
    change z ∈ points 3 g B.K at hz
    rw [R.locus] at hz
    exact hz
  obtain ⟨N,hN⟩ := hi _ hz'
  obtain ⟨A,hA⟩ := R.retains hz'.2 N
  exact ⟨A,hA.trans hN⟩

lemma event_lt (hx : x ∈ H.events) : H.f x < 1 :=
  (H.interior x).mp (H.critical_interior hx)

lemma buffer (ha : Adjacent H.events H.f x y) :
    ∃ p, 0 < p ∧ 0 < H.f x-p ∧ H.f y+p < 1 ∧ Isolated H.events H.f x y p :=
  ha.buffer H.finite H.distinct (H.pos x) (event_lt ha.2.1)

lemma isolated_band {p : ℝ} (hb : H.f y+p < 1) (hr : Isolated H.events H.f x y p) :
    ∀ z, H.f z ∈ Icc (H.f x-p) (H.f y+p) → Critical 3 H.f z → z = x ∨ z = y :=
  fun z hz hc => hr z ⟨(H.mem z).mpr (hz.2.trans hb.le),hc⟩ hz

theorem sort_step (hi : H.Label ι) (hp : H.Priority ι ρ)
    (hne : (inversions H.events H.f ρ).Nonempty) :
    ∃ G : B.Height, G.events = H.events ∧ G.Label ι ∧
      (inversions G.events G.f ρ).ncard < (inversions H.events H.f ρ).ncard := by
  obtain ⟨x,y,ha,hρ⟩ := inversion H.finite hne
  obtain ⟨p,hp₀,hx,hy,hr⟩ := buffer ha
  obtain ⟨L,hL⟩ := hi x ha.1
  obtain ⟨U,hU⟩ := hi y ha.2.1
  have hu : U.index ≤ L.index := by
    rw [hL,hU]
    exact le_of_not_gt fun h => hρ.not_ge (hp _ ha.1 _ ha.2.1 h).le
  have hxy := ha.2.2.1
  rcases Swap.adjacent L U H.smooth ha.1.2 ha.2.1.2 (H.morse _ ha.1) (H.morse _ ha.2.1)
    rfl hu hxy hp₀ (H.compact_band _ hy.le) (isolated_band hy hr) hx hy with
    ⟨r,⟨hl,hu⟩,g,R⟩ | ⟨r,⟨hl,hu⟩,g,R⟩
  · have hn (z : B.X) (hz : z ∈ H.events) (h : z ≠ y) : H.f z ≠ r := by
      intro he
      obtain rfl := (hr _ hz ⟨by linarith,by linarith⟩).resolve_right h
      linarith
    refine ⟨H.retune R hn,R.locus _,hi.retune R hn,?_⟩
    change (inversions (points 3 g B.K) g ρ).ncard < _
    rw [R.locus]
    have he := (R.elsewhere x ha.1.2 (ne_of_apply_ne _ hxy.ne)).self_of_nhds
    exact decrease H.finite ha hρ hp₀ hr (by rw [R.value,he];exact hu)
      (by rw [R.value];exact hl) (by rw [he];linarith)
      (fun z hz _ h => (R.elsewhere _ hz.2 h).self_of_nhds)
  have hn (z : B.X) (hz : z ∈ H.events) (h : z ≠ x) : H.f z ≠ r := by
    intro he
    obtain rfl := (hr _ hz ⟨by linarith,by linarith⟩).resolve_left h
    linarith
  refine ⟨H.retune R hn,R.locus _,hi.retune R hn,?_⟩
  change (inversions (points 3 g B.K) g ρ).ncard < _
  rw [R.locus]
  have he := (R.elsewhere y ha.2.1.2 (ne_of_apply_ne _ hxy.ne')).self_of_nhds
  exact decrease H.finite ha hρ hp₀ hr (by rw [R.value,he];exact hl)
    (by rw [he];linarith) (by rw [R.value];exact hu)
    (fun z hz h _ => (R.elsewhere _ hz.2 h).self_of_nhds)

theorem sort (hi : H.Label ι) (hp : H.Priority ι ρ) :
    ∃ G : B.Height, G.events = H.events ∧ G.Label ι ∧ G.Sorted ρ := by
  classical
  let P (n : ℕ) := ∃ G : B.Height, G.events = H.events ∧ G.Label ι ∧
    (inversions G.events G.f ρ).ncard = n
  have h : ∃ n, P n := ⟨_,H,rfl,hi,rfl⟩
  obtain ⟨G,he,hg,hn⟩ := Nat.find_spec h
  refine ⟨G,he,hg,fun x hx y hy hxy => ?_⟩
  by_contra! hρ
  have hG : G.Priority ι ρ := by unfold Priority;rw [he];exact hp
  obtain ⟨F,hF,hf,hd⟩ := sort_step hg hG ⟨(x,y),hx,hy,hxy,hρ⟩
  exact Nat.find_min h (hd.trans_eq hn) ⟨F,hF.trans he,hf,rfl⟩

theorem ordered (H : B.Height) :
    ∃ (G : B.Height) (ι : B.X → ℕ), G.events = H.events ∧ G.Label ι ∧ G.Sorted ι := by
  obtain ⟨ι,hi⟩ := H.label
  obtain ⟨G,hg⟩ := sort hi (ρ := ι) (fun _ _ _ _ h => h)
  exact ⟨G,ι,hg⟩

end TwoLink.External.FibreBody.Height
