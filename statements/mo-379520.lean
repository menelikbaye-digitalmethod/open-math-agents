import Mathlib

/-! # Detecting a four-cycle using common neighbours
A finite simple graph has a four-cycle exactly when two distinct vertices
have at least two common neighbours. The cycle need not be induced. This gives
a common-neighbour detection criterion, without a runtime bound.
Source: https://mathoverflow.net/questions/379520
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_379520

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ↔
    (∃ a c : V, a ≠ c ∧ 1 < (Finset.univ.filter (fun b => G.Adj a b ∧ G.Adj c b)).card) := by sorry

end OMA.S_mo_379520