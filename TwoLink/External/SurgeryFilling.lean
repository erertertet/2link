module

public import TwoLink.External.SurgeryBody

/-!
# Carrying a collared disk filling through interior surgery

On the closed disks the transfer is a local diffeomorphism and is
injective globally. Its effect on the incoming collar is the identity
in the original parameter on a sufficiently short interval.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace.Site

open Set Metric Topology Manifold Ambient
open scoped Manifold ContDiff

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m p q : ℕ} {V : Cobordism (Sphere 4)} {L : Link (Sphere 4) m}
    (D : Site V p q) (F : V.Filling L)

def Avoids : Prop :=
  ∀ z i, ∀ u ∈ closedBall (0 : E 3) 1, F.disk i u ≠ D.t.map z

variable (ha : D.Avoids F)

include ha in
theorem disk_off (i : Fin m) {u : E 3} (hu : u ∈ closedBall (0 : E 3) 1) :
    F.disk i u ∈ D.t.old := by
  rintro ⟨a,he⟩
  exact ha (a,0) i u hu he.symm

def filling (h : D.Simple) (F : V.Filling L) (ha : D.Avoids F) :
    (D.body h).Filling L where
  disk i := D.t.transfer ∘ F.disk i
  smooth i x hx :=
    (D.t.transfer_local D.smooth D.dim (D.disk_off F ha i hx)).contMDiffAt.comp x
      (F.smooth i x hx)
  immersion i x hx :=
    (((D.t.transfer_local D.smooth D.dim (D.disk_off F ha i hx)).isDiffImmersionAt
      (by simp)).comp
        (IsDiffImmersionAt.of_injective_of_finiteDimensional (F.immersion i x hx))).mfderiv_injective
  inj i _ hu _ hv e := F.inj i hu hv
    (D.t.transfer_inj (D.disk_off F ha i hu) (D.disk_off F ha i hv) e)
  disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact disjoint_left.mp (F.disjoint hij) ⟨u,hu,rfl⟩
      ⟨v,hv,D.t.transfer_inj (D.disk_off F ha j hv) (D.disk_off F ha i hu) he⟩
  into i _ hu :=
    (D.t.transfer_mem D.inside (D.disk_off F ha i hu)).mpr (F.into i hu)
  interior i _ hu :=
    (D.t.transfer_interior D.inside (D.disk_off F ha i (ball_subset_closedBall hu))).mpr
      (F.interior i hu)
  collar := by
    obtain ⟨a,ha,ha',he⟩ := F.collar
    refine ⟨max a (1-D.left.width),lt_max_of_lt_left ha,max_lt ha'
      (sub_lt_self _ D.left.positive),?_⟩
    intro i x r hr
    obtain ⟨⟨hl,hd⟩,hu⟩ := And.imp_left max_le_iff.mp hr
    change D.t.transfer (F.disk i (r • x.val)) = D.left.dst.c _
    rw [he i x r ⟨hl,hu⟩,D.left.near]
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith

def forget {W : Cobordism (Sphere 4)} (G : W.Filling L) (x : G.Outside) := x.val.val

theorem forget_embedding {W : Cobordism (Sphere 4)} (G : W.Filling L) :
    IsEmbedding (forget G) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem forget_range {W : Cobordism (Sphere 4)} (G : W.Filling L) {x : W.Y} :
    x ∈ range (forget G) ↔ x ∈ W.region ∧
      ∀ i, ∀ u ∈ closedBall (0 : E 3) 1, G.disk i u ≠ x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val.property,y.property⟩
  rintro ⟨hx,hy⟩
  exact ⟨⟨⟨x,hx⟩,hy⟩,rfl⟩

def outside (h : D.Simple) (F : V.Filling L) (ha : D.Avoids F) :
    Domain D.t F.Outside (D.filling h F ha).Outside where
  src := forget F
  dst := forget (D.filling h F ha)
  src_emb := forget_embedding _
  dst_emb := forget_embedding _
  original z := (forget_range _).mpr ⟨D.inside z,ha z⟩
  attached z := by
    refine (forget_range _).mpr ⟨Or.inr (mem_range_self _),?_⟩
    intro i u hu he
    change D.t.transfer (F.disk i u) = D.t.insert z at he
    rw [D.t.transfer_eq (D.disk_off F ha i hu)] at he
    exact ha _ i u hu (D.t.keep_eq_insert.mp he).2
  match_off x hx := by
    refine (forget_range (D.filling h F ha) (x := D.t.transfer x)).trans ?_
    rw [forget_range F]
    apply and_congr (D.t.transfer_mem D.inside hx)
    constructor
    · intro hz i u hu e
      exact hz i u hu (congrArg D.t.transfer e)
    intro hz i u hu e
    exact hz i u hu (D.t.transfer_inj (D.disk_off F ha i hu) hx e)

theorem group (D : Site V 2 2) (ha : D.Avoids F) [PathConnectedSpace F.Outside] (x : L.Exterior) :
    ∃ e : FundamentalGroup (D.filling D.simple F ha).Outside ((D.filling D.simple F ha).bottom x)
        ≃* FundamentalGroup F.Outside (F.bottom x),
      e.toMonoidHom.comp (FundamentalGroup.map (D.filling D.simple F ha).bottom x) =
        FundamentalGroup.map F.bottom x := by
  apply (D.outside D.simple F ha).group_of_base le_rfl le_rfl
  · exact fun z => D.t.frontier_old D.inside (incoming_frontier V z.val)
  · exact fun z => (D.left.zero z.val).symm

end TwoLink.External.SurgerySpace.Site
