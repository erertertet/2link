module

public import TwoLink.External.CurveCollar
public import TwoLink.External.CurveAnnulus

/-!
# Closing a ribbon to a wide annulus

Across the seam the core crosses the old circle at the center of
the window. The new annulus contains the entire chosen interval of
the old circle as one of its transverse fibres.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Curve

open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

def squeeze (k : ℝ) (z : ℝ × ℝ) := (z.1,k * spread z.2)

lemma squeeze_local {k : ℝ} (hk : 0 < k) : IsLocalDiffeomorph plane plane ∞ (squeeze k) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => k * spread z.2) :=
    contDiff_const.mul (spread_smooth.comp contDiff_snd)
  have hg : IsLocalDiffeomorph plane plane ∞ (graph (fun z => k * spread z.2)) := by
    intro z
    apply graph_local (Eventually.of_forall (fun p => hs.contDiffAt (x := p)))
    change deriv (fun u => k * spread u) z.2 ≠ 0
    rw [deriv_const_mul _ (spread_smooth.differentiable (by simp) _)]
    exact mul_ne_zero hk.ne' (spread_pos _).ne'
  have ht : IsLocalDiffeomorph plane plane ∞ Prod.swap :=
    plane_local (g := Prod.swap) (contDiff_snd.prodMk contDiff_fst) (contDiff_snd.prodMk contDiff_fst) (fun _ => rfl) (fun _ => rfl)
  exact fun z => (hg z).comp _ _ (ht _)

namespace Tube

variable {X : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
  {U Z : Tube X} {b : Sphere 1} {W : Window} {L w e k : ℝ} {R : ℝ × ℝ → X}

def bridgeMap (U : Tube X) (b : Sphere 1) (W : Window) (e k : ℝ) (z : ℝ × ℝ) :=
  U.map (rotate (W.angle k (z.1/e) z.2) b,z.1)

structure Ready (U : Tube X) (b : Sphere 1) (W : Window) (L w : ℝ)
    (R : ℝ × ℝ → X) (e k : ℝ) : Prop where
  collar : U.Collar b W L w R
  radial : k ∈ Ioc (0:ℝ) 1
  small : k ≤ w
  pos : 0 < e
  short : 2*e ≤ w

namespace Ready

variable (h : Ready U b W L w R e k)
include h

lemma long : 4*e < L := by linarith [h.short,h.collar.short]
lemma period : 0 < L := by linarith [h.long,h.pos]

lemma scale (u : ℝ) : |k * spread u| ≤ w := by
  rw [abs_mul,abs_of_pos h.radial.1]
  exact (mul_le_of_le_one_right h.radial.1.le
    ((spread_bound u).le.trans (by norm_num))).trans h.small

lemma cap {z : ℝ × ℝ} (hz : z ∈ seam e) : |z.1| ≤ w :=
  (show |z.1| < 2*e from hz).le.trans h.short

lemma time {z : ℝ × ℝ} (hz : z ∈ neck L e) : z.1 ∈ Icc 0 L :=
  ⟨(h.pos.trans hz.1).le,(hz.2.trans (sub_lt_self L h.pos)).le⟩

lemma match_angle {z y : ℝ × ℝ} (hy : y ∈ neck L e) (hs : y.1 = z.1) :
    W.angle k (z.1/e) z.2 = k * spread z.2 + W.d := by
  rw [W.angle_right ((one_le_div h.pos).mpr (hs ▸ hy.1.le)),add_comm]

lemma match_angle' {z y : ℝ × ℝ} (hy : y ∈ neck L e) (hs : y.1 = L+z.1) :
    W.angle k (z.1/e) z.2 = k * spread z.2 :=
  W.angle_left ((div_le_iff₀ h.pos).mpr (by linarith [hy.2])) _ _

lemma coincide {z y : ℝ × ℝ} (hz : z ∈ seam e) (hy : y ∈ neck L e) :
    cover b L z = cover b L y ↔ U.bridgeMap b W e k z = R (squeeze k y) := by
  rw [cover_cross h.pos h.long hz hy,bridgeMap,squeeze,eq_comm (a := U.map _),
    h.collar.meet y.1 (h.time hy) _ (h.scale y.2) _ _ (h.cap hz)]
  constructor
  · rintro ⟨he,h'|h'⟩
    · exact Or.inl ⟨h',by rw [h.match_angle (z := z) hy h',he]⟩
    · exact Or.inr ⟨h',by rw [h.match_angle' (z := z) hy h',he]⟩
  · rintro (⟨h',he⟩|⟨h',he⟩)
    · refine ⟨W.angle_inj h.radial (z.1/e) b ?_,Or.inl h'⟩
      dsimp only
      rw [he,show W.angle k (z.1/e) y.2 = _ from
        h.match_angle (z := (z.1,y.2)) hy h']
    · refine ⟨W.angle_inj h.radial (z.1/e) b ?_,Or.inr h'⟩
      dsimp only
      rw [he,show W.angle k (z.1/e) y.2 = _ from
        h.match_angle' (z := (z.1,y.2)) hy h']

lemma strips (hU : U.Smooth) : Strips b L e (U.bridgeMap b W e k) (R ∘ squeeze k) := by
  refine ⟨h.pos,h.long,?_,?_,?_,?_,fun _ hz _ hy => h.coincide hz hy⟩
  · exact fun z _ =>
      (((W.angle_local h.radial e) z).comp _ _ (angles_local b _)).comp _ _ (hU _)
  · exact fun z hz => (squeeze_local h.radial.1 z).comp _ _
      (h.collar.chart _ (h.time hz) _ (h.scale z.2))
  · rintro ⟨t,u⟩ _ ⟨s,v⟩ _ he
    obtain ⟨ha,hb⟩ := Prod.mk.inj (U.emb.injective he)
    change t = s at hb
    subst s
    exact Prod.ext rfl (W.angle_inj h.radial _ _ ha)
  · have hi (z) (hz : z ∈ neck L e) : squeeze k z ∈ Icc 0 L ×ˢ Icc (-w) w :=
      ⟨h.time hz,abs_le.mp (h.scale _)⟩
    intro z hz y hy he
    obtain ⟨ha,hb⟩ := Prod.mk.inj (h.collar.inj (hi z hz) (hi y hy) he)
    exact Prod.ext ha (spread_strict.injective (mul_left_cancel₀ h.radial.1.ne' hb))

end Ready


structure Wrap (U Z : Tube X) (b : Sphere 1) (W : Window) (L w : ℝ)
    (R : ℝ × ℝ → X) (e k : ℝ) : Prop extends Ready U b W L w R e k where
  smooth : Z.Smooth
  center : ∀ t u, |t| < 2*e →
    Z.map (rotate (t/L) b,u) = U.map (rotate (W.angle k (t/e) u) b,t)
  side : ∀ t u, e < t → t < L-e → Z.map (rotate (t/L) b,u) = R (t,k * spread u)

theorem Ready.wrap (h : Ready U b W L w R e k) (hU : U.Smooth) :
    ∃ Z, U.Wrap Z b W L w R e k := by
  obtain ⟨Z,hZ,h₁,h₂⟩ := (h.strips hU).annulus
  exact ⟨Z,h,hZ,fun t u ht => h₁ (t,u) ht,fun t u h₃ h₄ => h₂ (t,u) ⟨h₃,h₄⟩⟩

namespace Wrap

variable (h : U.Wrap Z b W L w R e k)
include h

lemma fibre (u : ℝ) : Z.map (b,u) = U.core (rotate (W.m + spread u) b) := by
  simpa [core] using h.center 0 u (by rw [abs_zero];linarith [h.pos])

lemma core_center {t : ℝ} (ht : |t| < 2*e) :
    Z.core (rotate (t/L) b) = U.map (rotate (W.center (t/e)) b,t) := by
  simpa [core] using h.center t 0 ht

lemma core_side {t : ℝ} (ht : e < t) (ht' : t < L-e) :
    Z.core (rotate (t/L) b) = R (t,0) := by
  simpa [core] using h.side t 0 ht ht'

lemma fibre_iff (a : Sphere 1) (u : ℝ) : Z.map (a,u) ∈ U.trace ↔ a = b := by
  refine ⟨?_,fun he => by rw [he,h.fibre];exact U.core_mem _⟩
  intro ha
  obtain ⟨⟨t,v⟩,hz,he⟩ := strips_cover b h.pos h.long (a,u)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rcases hz with h₁|h₁
  · rw [h.center t v h₁,U.map_trace_iff] at ha
    change t = 0 at ha
    simp [ha]
  · obtain ⟨x,hx⟩ := ha
    rw [core,h.side t v h₁.1 h₁.2] at hx
    rcases (h.collar.meet _ (h.time h₁) _ (h.scale v) x 0
      (by simpa using h.collar.pos.le)).mp hx.symm with hh|hh
    · exact False.elim ((h.pos.trans h₁.1).ne hh.1.symm)
    exact False.elim ((h₁.2.trans (sub_lt_self L h.pos)).ne (by simpa using hh.1))

lemma inter : U.trace ∩ Z.trace = {Z.core b} := by
  ext x
  constructor
  · rintro ⟨hx,a,rfl⟩
    obtain rfl := (h.fibre_iff a 0).mp hx
    rfl
  · rintro rfl
    exact ⟨(h.fibre_iff b 0).mpr rfl,Z.core_mem _⟩

lemma transverse (hU : U.Smooth) : U.Transverse Z := by
  intro x hx
  rw [h.inter] at hx
  obtain rfl := mem_singleton_iff.mp hx
  have h₀ : Z.core (rotate 0 b) ∈ U.trace := by
    rw [rotate_zero];exact (h.fibre_iff b 0).mpr rfl
  rw [← rotate_zero b,transverse_iff hU h.smooth h₀]
  have he : (fun s => U.scalar (Z.core (rotate s b))) =ᶠ[𝓝 0] (fun s => s*L) := by
    have ht : ∀ᶠ s : ℝ in 𝓝 0, |s*L| < 2*e :=
      (continuous_id.mul continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simp [h.pos] : |(0:ℝ)*L| < 2*e))
    filter_upwards [ht] with s hs
    have hc := h.core_center hs
    rw [mul_div_cancel_right₀ _ h.period.ne'] at hc
    rw [hc,scalar_map]
  rw [he.deriv_eq]
  simpa using h.period.ne'

end Wrap
end Tube
end TwoLink.External.Curve
