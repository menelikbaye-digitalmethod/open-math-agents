import Mathlib

/-! Source: https://mathoverflow.net/questions/360759 -/

namespace OMA.S_mo_360759

open Matrix
open scoped BigOperators

/-- Graph Fourier expansion, Parseval's identity, and diagonalization of the graph Laplacian. -/
theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (freq : V → ℝ),
      (∀ j, G.lapMatrix ℝ *ᵥ ⇑(b j) = freq j • ⇑(b j)) ∧
      ∀ x : EuclideanSpace ℝ V,
        (∑ j, b.repr x j • b j) = x ∧
        (∑ j, ‖b.repr x j‖ ^ 2) = ‖x‖ ^ 2 ∧
        (G.lapMatrix ℝ) *ᵥ ⇑x = ∑ j, (freq j * b.repr x j) • ⇑(b j) := by sorry

end OMA.S_mo_360759
