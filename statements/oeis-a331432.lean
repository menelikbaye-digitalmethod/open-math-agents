import Mathlib

/-!
# A331432 and Ser's Table IV

Source: https://oeis.org/A331432 (OEIS Foundation, CC BY-SA 4.0).
J. Ser, Les calculs formels des séries de factorielles (1933), pp. 86, 91–95.
Scan: https://oeis.org/A002720/a002720_4.pdf
Credit: @qitanda

The entry conjectures that its nonnegative triangle is the absolute value of
Ser's signed Table IV in every row. Table I gives the coefficient of f(k) in
w(j). Formula (22) on p. 91 expresses r(j) in terms of the w's. Table IV
uses the partial sums of r(j)/(j+1), as described on p. 95. Index row and
column from zero, including the row consisting of 1.
-/

namespace OMA.S_oeis_a331432

def binomProduct (n k : ℕ) : ℕ := n.choose k * (n + k + 1).choose k

/-- OEIS recurrence. For column zero this alternates between one and zero. -/
def triangle : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => binomProduct (n + 1) k - triangle n k

/-- Coefficient of f(k) in w(j), Ser's Table I. -/
def wCoeff (j k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k + 1) * j.choose k * (j + k).choose k

/-- Coefficient of f(k) in r(n), formula (22). -/
def rCoeff (n k : ℕ) : ℚ :=
  -(∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (2 * j + 1 : ℚ) * wCoeff j k)

/-- Coefficient of f(k) in the truncated half-sum of Table IV. -/
def tableIV (h k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (h + 1), rCoeff j k / (j + 1 : ℚ)

theorem main : ∀ h k : ℕ, k ≤ h → |tableIV h k| = (triangle h k : ℚ) := by
  sorry

end OMA.S_oeis_a331432
