import Mathlib.Data.Nat.Basic

/-!
# A075789. Conjectured zeros for differences of two perfect powers

Source: https://oeis.org/A075789 (OEIS Foundation, CC BY-SA 4.0).
Credit: @speech115

The table https://oeis.org/A075789/b075789.txt covers indices 1 through 105.
The entry assigns zero exactly when no admissible representation exists.
The minimizations of the larger power and its exponent apply to nonzero terms.
-/

namespace OMA.S_oeis_a075789

/-- Indices whose entries are zero in the published table. -/
def zeroIndices : List ℕ :=
  [6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102]

theorem main : ∀ n ∈ zeroIndices,
    ¬ ∃ r s i j : ℕ, 0 < r ∧ 0 < s ∧ 1 < i ∧ 1 < j ∧ r ^ i = s ^ j + n := by
  sorry

end OMA.S_oeis_a075789
