import Mathlib

/-!
# Determinant of a matrix filled with elements of the Thue–Morse sequence

Source: https://mathoverflow.net/questions/314742
Credit: @JeremyDevs

Question (MathOverflow 314742, 2018). Let `n` be a positive integer. Fill a square `n × n`
matrix row-by-row with the first `n^2` elements of the Thue–Morse sequence (with indexes from `0`
to `n^2 - 1`) and let `D_n` be its determinant. For which `n` does `D_n ≠ 0` hold? A brute-force
search found only 5 cases: `D_2 = -1`, `D_11 = 9`, `D_13 = -9`, `D_19 = 270`, `D_23 = -900`, and
no other cases for `n ≤ 1940`. Are there any other cases except these five?

`main` states that `D_n ≠ 0` exactly for `n ∈ {2, 11, 13, 19, 23}`.

Conventions:
* The Thue–Morse sequence is `t_i = (sum of the binary digits of i) mod 2` (`t_0 = 0, t_1 = 1`),
  as an integer; the matrix entry in row `i`, column `j` (0-based) is `t_{n i + j}`.
-/

namespace OMA.S_mo_314742

/-- The Thue–Morse sequence `0, 1, 1, 0, 1, 0, 0, 1, ...`. -/
def tm (i : ℕ) : ℤ := (((Nat.digits 2 i).sum % 2 : ℕ) : ℤ)

/-- The `n × n` determinant of the first `n^2` Thue–Morse terms is nonzero exactly for
`n = 2, 11, 13, 19, 23`. -/
theorem main : ∀ n : ℕ, 0 < n →
    ((Matrix.of fun i j : Fin n => tm (n * i + j)).det ≠ 0 ↔
      n ∈ ({2, 11, 13, 19, 23} : Finset ℕ)) := by
  sorry

end OMA.S_mo_314742
