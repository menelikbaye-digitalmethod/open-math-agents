import Mathlib

/-!
# MathOverflow 477021: Infinitely many well-separated grids from a fixed set of points

Source: https://mathoverflow.net/questions/477021
Credit: Sudharsan Rajendiran

Take finitely many points `x_1, ..., x_n` in `[0, 1]`. The uniform grid of size `L` is the set
of points `l / L` for `l = 1, ..., L - 1` (endpoints excluded). The asker asks to show that
there is a constant `c > 0` such that for infinitely many grid sizes `L` every point `x_k` is at
distance at least `c / L` from every grid point. We state this claim.

Conventions: the grid points are `l / L` for `1 ≤ l ≤ L - 1`, as in the asker's definition of the
grid (the displayed minimum writes `l = 1, ..., L`, which would include the endpoint `1` and make
the claim fail for `x_k = 1`; we follow the stated grid definition). Grid sizes are positive
natural numbers.
-/

namespace OMA.S_mo_477021

theorem main :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
      ∃ c : ℝ, 0 < c ∧
        Set.Infinite {L : ℕ | 0 < L ∧
          ∀ k : Fin n, ∀ l ∈ Finset.Icc 1 (L - 1),
            c / (L : ℝ) ≤ |x k - (l : ℝ) / (L : ℝ)|} := by
  sorry

end OMA.S_mo_477021
