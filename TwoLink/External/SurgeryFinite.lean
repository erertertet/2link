module

public import TwoLink.External.SurgeryCircleStep
public import TwoLink.External.SurgeryReduction

/-!
# Realizing a finitely normally generated quotient on the exterior

The composite of two adjacent surgeries has the expected kernel by
the normal closure formula for a surjective homomorphism. Starting with
any extension of the bottom epimorphism to an exterior, use the finite
presentation of the target to obtain an isomorphism after finitely many
surgeries. No connected sum to add generators is required.
-/

@[expose] public section
noncomputable section

namespace TwoLink.External.SurgerySpace

open Set Function Ambient TwoLink.Algebra FrameTube.Product

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {A B C : Type} [Group A] [Group B] [Group C]

theorem kernel_insert {r : A →* B} {q : B →* C} {s : Set A} {z : A}
    (hr : Surjective r) (h : r.ker = Subgroup.normalClosure s)
    (hq : q.ker = Subgroup.normalClosure {r z}) :
    (q.comp r).ker = Subgroup.normalClosure (insert z s) := by
  change q.ker.comap r = _
  rw [hq,← image_singleton,← Subgroup.map_normalClosure _ r hr,
    Subgroup.comap_map_eq,h,← Subgroup.normalClosure_union,singleton_union]

theorem equiv_of_kernel {r : A →* B} {q : A →* C}
    (hr : Surjective r) (hq : Surjective q) (h : r.ker = q.ker) :
    ∃ e : B ≃* C, e.toMonoidHom.comp r = q := by
  let f := r.liftOfSurjective hr ⟨q,h.le⟩
  have hf (a : A) : f (r a) = q a := by simp [f]
  have hi : Injective f := (MonoidHom.ker_eq_bot_iff _).mp (le_bot_iff.mp (by
    intro b hb
    obtain ⟨a,rfl⟩ := hr b
    rw [MonoidHom.mem_ker,hf] at hb
    exact show r a = 1 from show a ∈ r.ker by rw [h]; exact hb))
  have hs : Surjective f := by
    intro c
    obtain ⟨a,rfl⟩ := hq c
    exact ⟨r a,hf a⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩,MonoidHom.ext hf⟩

variable {m k : ℕ} {L : Ambient.Link (Sphere 4) m} {V : Cobordism (Sphere 4)}

theorem circle_finite (F : V.Filling L) [PathConnectedSpace F.Outside]
    (R : StableOn (inside V.region) k) (x : L.Exterior)
    {s : Set (FundamentalGroup F.Outside (F.bottom x))} (hs : s.Finite) :
    ∃ (W : Cobordism (Sphere 4)) (G : W.Filling L) (j : ℕ), PathConnectedSpace G.Outside ∧
      Nonempty (StableOn (inside W.region) j) ∧
      ∃ r : FundamentalGroup F.Outside (F.bottom x) →* FundamentalGroup G.Outside (G.bottom x),
        Surjective r ∧ r.comp (FundamentalGroup.map F.bottom x) = FundamentalGroup.map G.bottom x ∧
        r.ker = Subgroup.normalClosure s := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨V,F,k,inferInstance,⟨R⟩,MonoidHom.id _,surjective_id,rfl,by simp⟩
  | @insert z t _ _ ih =>
    obtain ⟨W,G,j,hG,⟨S⟩,r,hr,hb,hk⟩ := ih
    obtain ⟨Y,H,hH,hS,q,hq,he,hl⟩ := circle_step G S x (r z)
    exact ⟨Y,H,j+1,hH,hS,q.comp r,hq.comp hr,by rw [MonoidHom.comp_assoc,hb,he],
      kernel_insert hr hk hl⟩

theorem mark_exterior {P : Type} [Group P] (F : V.Filling L) [PathConnectedSpace F.Outside]
    (R : StableOn (inside V.region) k) (x : L.Exterior)
    [Group.FG (FundamentalGroup F.Outside (F.bottom x))]
    (φ : L.GroupAt x →* P) (hφ : Surjective φ) (hp : Group.IsFinitelyPresented P)
    (f : FundamentalGroup F.Outside (F.bottom x) →* P)
    (hf : f.comp (FundamentalGroup.map F.bottom x) = φ) :
    ∃ (W : Cobordism (Sphere 4)) (G : W.Filling L) (j : ℕ), PathConnectedSpace G.Outside ∧
      Nonempty (StableOn (inside W.region) j) ∧ G.Marked φ := by
  have h : Surjective f := by
    intro c
    obtain ⟨a,rfl⟩ := hφ c
    exact ⟨_,DFunLike.congr_fun hf a⟩
  obtain ⟨s,hs,he⟩ := finite_normal_kernel f h
  obtain ⟨W,G,j,hG,hR,r,hr,hb,hk⟩ := circle_finite F R x hs
  obtain ⟨e,hi⟩ := equiv_of_kernel hr h (hk.trans he)
  refine ⟨W,G,j,hG,hR,e,?_⟩
  rw [← hb,← MonoidHom.comp_assoc,hi,hf]

end TwoLink.External.SurgerySpace

namespace TwoLink.External

open TwoLink.Ambient TwoLink.Algebra SurgerySpace

attribute [local instance] Cobordism.hausdorff Cobordism.countable Cobordism.smooth

variable {m k : ℕ} {L : TwoLink m} {V : Cobordism (Sphere 4)}

/-- Any extension of the prime projection gives an actual marked filling
after surgery. Surjectivity of the extension follows from the bottom map. -/
theorem mark_prime_exterior (hm : 2 ≤ m) (F : V.Filling (fromSphere L))
    [PathConnectedSpace F.Outside] (R : FrameTube.Product.StableOn (inside V.region) k)
    (x : L.Complement) [Group.FG (FundamentalGroup F.Outside (F.bottom x))]
    (f : FundamentalGroup F.Outside (F.bottom x) →* PrimeQuotient (L.LinkGroup x))
    (hf : f.comp (FundamentalGroup.map F.bottom x) = primeProjection (L.LinkGroup x)) :
    Nonempty (StableState L x) := by
  obtain ⟨W,G,j,hG,⟨S⟩,h⟩ := mark_exterior F R x _ (primeProjection_surjective _)
    (prime_quotient_is_slicing_group hm L x).fp f hf
  exact ⟨⟨W,G,hG,S.framedOn,h⟩⟩

end TwoLink.External
