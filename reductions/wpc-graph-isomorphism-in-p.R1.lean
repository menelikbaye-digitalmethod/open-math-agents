import OMAStatements.S_wpc_graph_isomorphism_in_p
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.R_wpc_graph_isomorphism_in_p_R1

open OMA.S_wpc_graph_isomorphism_in_p

/-- Uniformly encode arbitrary graphs into half-regular graphs that stay
connected under small vertex deletions and have a clique of linear size. -/
def H1 : Prop :=
  ∃ f : FiniteGraph → FiniteGraph,
    (∀ g, (f g).n = 64*g.n+126 ∧
      (∀ u, 2*(Nat.card ((f g).graph.neighborSet u)+1) = (f g).n) ∧
      (∀ u v, ∃ p : (f g).graph.Walk u v, p.length ≤ 3) ∧
      Nonempty ((⊤ : SimpleGraph (Fin (3*(f g).n/8))) ↪g (f g).graph) ∧
      ∀ D : Finset (Fin (f g).n), D.card < (f g).n/32 →
        ((f g).graph.induce {v | v ∉ D}).Connected) ∧
    (∀ g h, isIsomorphic (f g,f h) = isIsomorphic (g,h)) ∧
    ∀ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
        (fun p => a (f p.1,f p.2)))

/-- Decide GI when both inputs have a large clique, the given regularity and
diameter bounds, and stay connected after deletion of fewer than a fixed
fraction of the vertices. -/
def H2 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph,
      (∀ u, 2*(Nat.card (g.graph.neighborSet u)+1) = g.n) →
      (∀ u, 2*(Nat.card (h.graph.neighborSet u)+1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      Nonempty ((⊤ : SimpleGraph (Fin (3*g.n/8))) ↪g g.graph) →
      Nonempty ((⊤ : SimpleGraph (Fin (3*h.n/8))) ↪g h.graph) →
      (∀ D : Finset (Fin g.n), D.card < g.n/32 → (g.graph.induce {v | v ∉ D}).Connected) →
      (∀ D : Finset (Fin h.n), D.card < h.n/32 → (h.graph.induce {v | v ∉ D}).Connected) →
      a (g,h) = isIsomorphic (g,h)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  rintro ⟨f, shape, reflects, compose⟩ ⟨a, machine, correct⟩
  have result : (fun p : FiniteGraph × FiniteGraph => a (f p.1, f p.2)) = isIsomorphic := by
    funext p
    obtain ⟨_, gr, gw, gc, gd⟩ := shape p.1
    obtain ⟨_, hr, hw, hc, hd⟩ := shape p.2
    exact (correct (f p.1) (f p.2) gr hr gw hw gc hc gd hd).trans (reflects p.1 p.2)
  simpa only [result] using compose a machine

end OMA.R_wpc_graph_isomorphism_in_p_R1
