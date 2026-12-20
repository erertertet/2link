module

public import TwoLink.External.EngulfLattice
public import TwoLink.External.EngulfParam

/-!
# A compact smooth relation containing the graph of a local compression

We retain the extra limiting pairs at points of the dual grid. This keeps
the relation compact, even though there is no continuous extension of the
compression at those points.
-/

@[expose] public section
noncomputable section
namespace TwoLink.External.Engulf.Mesh

open Set Filter Topology Function Grid
open scoped ContDiff

variable {R : ℝ} (m : Mesh R)

def pair (l : Label ((R+2)/m.δ)) (u : E 5) : E 5 × E 5 :=
  (m.δ • l.point u,m.b.solve (m.δ • l.point u,m.δ • l.velocity u))

lemma pair_smooth (l : Label ((R+2)/m.δ)) {u : E 5} (h : u ∈ sector) :
    ContDiffAt ℝ ∞ (m.pair l) u := by
  have hp : ContDiffAt ℝ ∞ (fun u => m.δ • l.point u) u :=
    (contDiffAt_const (c := m.δ)).smul l.point_smooth.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun u => m.δ • l.velocity u) u :=
    (contDiffAt_const (c := m.δ)).smul (l.velocity_smooth h)
  have hd : m.b.C * ‖m.δ • l.velocity u‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos m.pos,mul_comm m.δ]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (l.velocity_bound h) m.pos.le) m.b.pos.le).trans_lt m.contract
  have hs := m.b.solve_smooth (m.δ • l.point u) hd
  have hc := hs.comp (f := fun z => (m.δ • l.point z,m.δ • l.velocity z)) u (hp.prodMk hv)
  exact hp.prodMk hc

def relation : Set (E 5 × E 5) := ⋃ l, m.pair l '' sector

lemma diagram : Diagram m.relation :=
  ⟨Label ((R+2)/m.δ),inferInstance,m.pair,fun _ => sector,
    fun l => ⟨compact_sector,fun _ h => m.pair_smooth l h⟩,rfl⟩

lemma graph_mem {x : E 5} (hx : ‖x‖ ≤ R+2) (hn : x ∉ m.bad) :
    (x,m.f 0 x) ∈ m.relation := by
  obtain ⟨l,u,hu,hp,hv⟩ := boxed ((m.domain_iff _).mpr hx) (m.off_grid hx hn)
  refine mem_iUnion.mpr ⟨l,u,hu,?_⟩
  rw [pair,hp,smul_inv_smul₀ m.pos.ne',← hv,f,Cutoff.applyField,disp,reg_zero,sub_zero,mul_one]

end TwoLink.External.Engulf.Mesh
