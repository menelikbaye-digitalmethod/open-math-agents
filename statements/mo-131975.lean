import Mathlib

/-!
# Vanishing divided differences on equally spaced grids

Source: https://mathoverflow.net/questions/131975

The question starts with arbitrary real-valued functions on the unit interval.
The optional smoothness hypothesis is omitted in this formulation. The divided
difference of order n starts at node i and ends at node i+n.
-/

namespace OMA.S_mo_131975

noncomputable def dividedDifference (f nodes : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n + 1, i =>
    (dividedDifference f nodes n (i + 1) - dividedDifference f nodes n i) /
      (nodes (i + n + 1) - nodes i)

theorem main :
    ∀ (N : ℕ) (f : ℝ → ℝ),
      (∀ m : ℕ, 0 < m →
        dividedDifference (fun i => f ((i : ℝ) / (N + m : ℕ)))
          (fun i => (i : ℝ) / (N + m : ℕ)) (N + m) 0 = 0) →
      ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x = f x := by
  sorry

end OMA.S_mo_131975
