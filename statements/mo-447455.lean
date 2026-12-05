import Mathlib

/-!
# On H. Cohen's four continued fractions for zeta(3), zeta(5), zeta(7)

Source: https://mathoverflow.net/questions/447455
Credit: @zarnab222-dev

The asker observes that the three degree-5 recurrences
(n+1)^5 u(n+1) = (2n+1)(n^4+2n^3+10n^2+9n+3) u(n) - n^5 u(n-1) (and the variants with constant
terms 7, and with 20n^2+19n+13) are satisfied by polynomial sequences:
alpha(m) = (m^3+1)/(m+1), beta(m) = m^3-(m-1)^3, gamma(m) = (m^5-(m-1)^5+3m^3-3(m-1)^3)/4,
listed as 1, 3, 7, 13, ... from alpha(1) = beta(1) = gamma(1) = 1.
This states the three recurrences with the listed sequences as the solutions u(n) = alpha(n+1),
beta(n+1), gamma(n+1) for n = 0, 1, 2, ... (so u(0) = 1 is the first listed term, which is the
indexing under which the recurrences hold), for every natural number n, computed in the rationals.
-/

namespace OMA.S_mo_447455

/-- alpha(m) = (m^3+1)/(m+1). -/
def alpha (m : ℚ) : ℚ := (m ^ 3 + 1) / (m + 1)

/-- beta(m) = m^3-(m-1)^3. -/
def beta (m : ℚ) : ℚ := m ^ 3 - (m - 1) ^ 3

/-- gamma(m) = (m^5-(m-1)^5+3m^3-3(m-1)^3)/4. -/
def gamma (m : ℚ) : ℚ := (m ^ 5 - (m - 1) ^ 5 + 3 * m ^ 3 - 3 * (m - 1) ^ 3) / 4

theorem main : ∀ n : ℕ,
    ((n : ℚ) + 1) ^ 5 * alpha ((n : ℚ) + 2) =
        (2 * n + 1) * ((n : ℚ) ^ 4 + 2 * n ^ 3 + 10 * n ^ 2 + 9 * n + 3) * alpha ((n : ℚ) + 1)
          - (n : ℚ) ^ 5 * alpha (n : ℚ) ∧
    ((n : ℚ) + 1) ^ 5 * beta ((n : ℚ) + 2) =
        (2 * n + 1) * ((n : ℚ) ^ 4 + 2 * n ^ 3 + 10 * n ^ 2 + 9 * n + 7) * beta ((n : ℚ) + 1)
          - (n : ℚ) ^ 5 * beta (n : ℚ) ∧
    ((n : ℚ) + 1) ^ 5 * gamma ((n : ℚ) + 2) =
        (2 * n + 1) * ((n : ℚ) ^ 4 + 2 * n ^ 3 + 20 * n ^ 2 + 19 * n + 13) * gamma ((n : ℚ) + 1)
          - (n : ℚ) ^ 5 * gamma (n : ℚ) := by
  sorry

end OMA.S_mo_447455
