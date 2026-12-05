import Mathlib

/-!
# OEIS A401614: minimal total height of a self-consistent visibility skyline

Source: https://oeis.org/A401614
Credit: Sudharsan Rajendiran

An `n`-building skyline is an `n`-tuple `(h_1, ..., h_n)` of nonnegative integer heights. Building
`i` sees building `j` if every intermediate building `k` (strictly between `i` and `j`) has its
rooftop `(k, h_k)` on or below the straight line joining `(i, h_i)` and `(j, h_j)`. A skyline is
valid if every building `i` sees exactly `h_i` other buildings in total (to its left and right).
A401614(n) is the minimal total height of a valid `n`-building skyline. The OEIS entry conjectures
`a(n+1) ≥ a(n) + 2`. Since `a(0) = a(1) = 0`, the inequality fails at `n = 0`, so we state it for
`n ≥ 1` (the listed first differences are `0, 2, 2, 2, 4, ...`).

Conventions: a skyline is `h : Fin n → ℕ`. For `k` strictly between `i` and `j`, the rooftop
condition is `h_k |j - i| ≤ h_i |j - k| + h_j |k - i|` in `ℤ` (the line condition multiplied by
`|j - i| > 0`). To avoid depending on a convention for `n` with no valid skyline, we state
`a(n+1) ≥ a(n) + 2` in the equivalent form: for `n ≥ 1`, every valid `(n+1)`-building skyline has
total height at least `2` more than that of some valid `n`-building skyline.
-/

namespace OMA.S_oeis_a401614

/-- In the skyline `h`, building `i` sees building `j`: they are distinct and every building
strictly between them has its rooftop on or below the segment joining their rooftops. -/
def Sees {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k : Fin n, (i < k ∧ k < j ∨ j < k ∧ k < i) →
    (h k : ℤ) * |(j : ℤ) - i| ≤ (h i : ℤ) * |(j : ℤ) - k| + (h j : ℤ) * |(k : ℤ) - i|

/-- A skyline is valid if each building of height `h_i` sees exactly `h_i` other buildings. -/
def Valid {n : ℕ} (h : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, Nat.card {j : Fin n // Sees h i j} = h i

/-- A401614(n): the minimal total height of a valid `n`-building skyline. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ h : Fin n → ℕ, Valid h ∧ ∑ i, h i = t}

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ s : Fin (n + 1) → ℕ, Valid s →
      ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) + 2 ≤ ∑ i, s i := by
  sorry

end OMA.S_oeis_a401614
