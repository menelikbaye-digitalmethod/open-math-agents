import OMAStatements.S_mo_251557
import Mathlib

-- Problem: Localizing Bondy's metaconjecture on hamiltonicity (MathOverflow 251557)
-- Upstream: statements/mo-251557.lean (declaration OMA.S_mo_251557.main)
-- Credit: @marcusbuffett
-- Refutation from the answer of 12 October 2026 on the source page: take P = has exactly two
-- vertices. Locally P means every vertex has degree 2, so a connected locally P graph is a
-- cycle through all its vertices, hence Hamiltonian; but the 4-cycle is locally P and has no
-- triangle, so it is not pancyclic.

namespace OMA.P251557

open OMA.S_mo_251557
open SimpleGraph

/-- The property used to refute the conjecture: the graph has exactly two vertices. -/
def TwoVertices (W : Type) (_ : SimpleGraph W) : Prop := Nat.card W = 2

theorem twoVertices_isGraphProperty : IsGraphProperty TwoVertices := by
  intro W W' H H' ⟨e⟩
  simp only [TwoVertices, Nat.card_congr e.toEquiv]

theorem isCycles_of_locally {V : Type} {G : SimpleGraph V} (h : IsLocally TwoVertices G) :
    G.IsCycles := by
  intro v _
  have := h v
  simp only [TwoVertices] at this
  rwa [← Nat.card_coe_set_eq]

theorem hamiltonian_of_locally (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc : G.Connected) (_h3 : 3 ≤ Fintype.card V) (hl : IsLocally TwoVertices G) :
    G.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hc.nonempty
  have hv2 : Nat.card (G.neighborSet v) = 2 := hl v
  have hn : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [← Nat.card_coe_set_eq, hv2]
    omega
  obtain ⟨p, hp, hverts⟩ := (isCycles_of_locally hl).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) rfl hn
  refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr ⟨hp, fun b => ?_⟩⟩
  have hb : b ∈ p.support := by
    rw [← Walk.mem_verts_toSubgraph, hverts]
    exact ConnectedComponent.eq.mpr (hc.preconnected b v)
  have hbt : b ∈ p.support.tail := by
    rcases (Walk.mem_support_iff p).mp hb with rfl | h
    · exact Walk.end_mem_tail_support hp.not_nil
    · exact h
  exact List.count_eq_one_of_mem hp.support_nodup hbt

theorem c4_locally : IsLocally TwoVertices (cycleGraph 4) := by
  intro v
  show Nat.card _ = 2
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact cycleGraph_degree_three_le

theorem c4_no_triangle (u : Fin 4) (c : (cycleGraph 4).Walk u u) (hl : c.length = 3) : False := by
  have h0 := c.adj_getVert_succ (i := 0) (by omega)
  have h1 := c.adj_getVert_succ (i := 1) (by omega)
  have h2 := c.adj_getVert_succ (i := 2) (by omega)
  rw [Walk.getVert_zero] at h0
  rw [show 2 + 1 = c.length by omega, Walk.getVert_length] at h2
  have key : ∀ a b d : Fin 4, (cycleGraph 4).Adj a b → (cycleGraph 4).Adj b d →
      (cycleGraph 4).Adj d a → False := by decide
  exact key _ _ _ h0 h1 h2

end OMA.P251557

open OMA.P251557 OMA.S_mo_251557 SimpleGraph in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251557.main) := by
  intro h
  obtain ⟨u, c, -, hc⟩ := h TwoVertices twoVertices_isGraphProperty hamiltonian_of_locally
    (Fin 4) (cycleGraph 4) cycleGraph_connected (by simp) c4_locally 3 le_rfl (by simp)
  exact c4_no_triangle u c hc
