import Mathlib

/-!
# A120863: The fixed-k dispersion for Q = 13

Source: https://oeis.org/A120863
Credit: @harryxo

Let α = (1 + √13)/2 and r = (11 + 3√13)/2. The array starts its first row at 1
and each subsequent row at the least positive integer absent from earlier rows.
If a row starts at n, its second term is floor(r*n) - floor(3*frac(α*n)) + 3.
Subsequent terms satisfy the recurrence x(h+2) = 11*x(h+1) - x(h).

Every positive integer occurs exactly once and the rows are mutually interspersed.
In each row the positive integer k in (j+k+1)² - 4*k = 13*n² stays fixed as n
runs through the row and j ranges over positive integers.

Formalization notes
* Row and column indices are positive and follow the OEIS convention. The value at
  column 0 is unused. Reading by ascending antidiagonals is the serialization
  of the array, while the claims are about its entries.
* The printed floor expression is evaluated in ℤ and converted to ℕ. It is
  positive on the domain. The row recurrence uses natural subtraction, with no
  truncation since 11*x(h+1) is at least x(h).
* The least-unused rule is expressed via the infimum of the corresponding set
  of naturals. IsLeast asserts that the set contains the selected number.
* For each earlier and later row, interspersion means consecutive entries of
  the earlier row bracket the first and all subsequent entries of the later row.
* The final conjunct asserts the fixed-k property using positive integer witnesses
  to the Diophantine equation. Several different rows can use the same k.
-/

namespace OMA.S_oeis_a120863

noncomputable def alpha : ℝ := (1 + Real.sqrt 13) / 2

noncomputable def f (n : ℕ) : ℕ :=
  (⌊((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ)⌋ -
    ⌊3 * Int.fract (alpha * (n : ℝ))⌋ + 3).toNat

noncomputable def row (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => n
  | 2 => f n
  | h + 3 => 11 * row n (h + 2) - row n (h + 1)

noncomputable def rowStart (g : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ r : ℕ, 1 ≤ r → r < g → ∀ h : ℕ, 1 ≤ h → row (rowStart r) h ≠ n}
termination_by g
decreasing_by omega

noncomputable def D (g h : ℕ) : ℕ := row (rowStart g) h

theorem main :
    D 1 1 = 1 ∧
    (∀ g : ℕ, 1 ≤ g → IsLeast
      {n : ℕ | 0 < n ∧ ∀ r : ℕ, 1 ≤ r → r < g → ∀ h : ℕ, 1 ≤ h → D r h ≠ n}
      (D g 1)) ∧
    (∀ n : ℕ, 0 < n → ∃! gh : ℕ × ℕ, 1 ≤ gh.1 ∧ 1 ≤ gh.2 ∧ D gh.1 gh.2 = n) ∧
    (∀ g r : ℕ, 1 ≤ g → g < r → ∃ h : ℕ, 1 ≤ h ∧
      ∀ t : ℕ, D g (h + t) < D r (1 + t) ∧ D r (1 + t) < D g (h + t + 1)) ∧
    (∀ g : ℕ, 1 ≤ g → ∃ k : ℤ, 0 < k ∧
      ∀ h : ℕ, 1 ≤ h → ∃ j : ℤ, 0 < j ∧
        (j + k + 1) ^ 2 - 4 * k = 13 * (D g h : ℤ) ^ 2) := by
  sorry

end OMA.S_oeis_a120863
