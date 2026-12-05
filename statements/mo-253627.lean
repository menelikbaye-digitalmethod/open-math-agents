import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Submatrix with small sum of elements

Source: https://mathoverflow.net/questions/253627
Credit: @Zejzz

The source asks for an improvement over the averaging guarantee when each row
and column contains every integer from 1 through n. We state an explicit
uniform bound for that Latin-square question, for every nontrivial size
1 <= m < n. The submatrix selects rows and columns independently, as in the
source and its answer; they need not be contiguous or the same set.

Symbols are encoded by Fin n: the actual positive matrix entry is A i j + 1.
Bijectivity of every row and column expresses the Latin-square condition.
No symmetry assumption is needed, so symmetric Latin squares are included.

The usual averaging bound is m^2*(n+1)/2. The displayed correction is positive
for every 1 <= m < n, and recovers the exact bound 1 when m = 1. This is a
quantitative improvement, not a claim of optimality or of a constant-factor
asymptotic improvement in the regimes also discussed in the source comments.
-/

namespace OMA.S_mo_253627

open scoped BigOperators

theorem main :
    ∀ n m : ℕ, 1 ≤ m → m < n →
      ∀ A : Fin n → Fin n → Fin n,
        (∀ i, Function.Bijective (A i)) →
        (∀ j, Function.Bijective (fun i => A i j)) →
        ∃ R C : Finset (Fin n), R.card = m ∧ C.card = m ∧
          (∑ i ∈ R, ∑ j ∈ C, (((A i j).val : ℝ) + 1)) ≤
            (m : ℝ)^2 * ((n : ℝ) + 1) / 2 -
              (m : ℝ) * ((n : ℝ) - (m : ℝ))^2 / (2 * ((n : ℝ) - 1)) := by
  sorry

end OMA.S_mo_253627
