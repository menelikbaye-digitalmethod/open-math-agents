import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The algebraic connectivity of graphs with large isoperimetric number

Source: https://mathoverflow.net/questions/278663
Credit: @marcusbuffett

An edge cut counts ordered pairs from the chosen side to its complement, so
each crossing edge contributes once. The lower bound on the second Laplacian
eigenvalue is expressed by the Rayleigh inequality on zero-sum vectors.
-/

namespace OMA.S_mo_278663

def HasExpansionAtLeastOne {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    S.card ≤ ((S.product Sᶜ).filter fun e => G.Adj e.1 e.2).card

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ≤ Fintype.card V → HasExpansionAtLeastOne G →
      ∀ x : V → ℝ, (∑ v, x v) = 0 →
        (∑ v, x v ^ 2) ≤ Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x := by
  sorry

end OMA.S_mo_278663
