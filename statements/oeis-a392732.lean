import Mathlib

/-!
# OEIS A392732: Least m such that 2^(k(k-1)/2), k = 1..n, are pairwise incongruent mod m

Source: https://oeis.org/A392732
Credit: Sudharsan Rajendiran

A392732(n) is the least positive integer `m` such that the `n` numbers `2^(k(k-1)/2)`, `k = 1..n`,
are pairwise incongruent modulo `m`; offset 1, data `1, 2, 4, 5, 13, 17, 17, 17, 47, ...`.
Zhi-Wei Sun (Jan 2026) conjectured, for `D(c,n)` the least positive `m` such that the numbers
`c^(k(k-1)/2)` (`k = 1..n`) are pairwise incongruent modulo `m` (so A392732(n) = `D(2,n)`), that:
(i) `D(c,n)/n -> 4` as `n -> infinity`, for every integer `c` with `|c| > 1`;
(ii) if neither `c` nor `-c` is congruent to `3` mod `8` (and `|c| > 1`), then `D(c,n)` is prime for
every `n > |c| + 1`;
(iii) if `c == 3` or `c == -3 (mod 8)`, then `{D(c,n) : n > 0}` contains infinitely many powers of `2`;
(iv) with `E(c) = {n > 0 : D(c,n) is not prime}`: `E(2) = E(-2) = E(4) = E(6) = E(-6) = {1,3}`,
`E(-4) = {1,5}`, `E(7) = {1,2}`, `E(-7) = E(8) = E(-8) = E(9) = E(-9) = {1}`, `E(10) = {1,3,4,5}` and
`E(-10) = {1,3,4}`. All four parts are stated as one conjunction.

Conventions: `c : ℤ`; the exponent `k(k-1)/2` is computed in `ℕ`; `D c n` is the `sInf` of the set of
valid moduli (this set is nonempty when `|c| > 1`, since the `n` powers are then distinct integers);
`c == 3 (mod 8)` is `c % 8 = 3` (Euclidean remainder in `ℤ`), and `c == -3 (mod 8)` is `(-c) % 8 = 3`.
-/

namespace OMA.S_oeis_a392732

/-- `m` separates the numbers `c^(k(k-1)/2)`, `k = 1..n`: they are pairwise incongruent mod `m`. -/
def Separates (c : ℤ) (n m : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, i ≠ j →
    ¬ c ^ (i * (i - 1) / 2) ≡ c ^ (j * (j - 1) / 2) [ZMOD (m : ℤ)]

/-- `D(c,n)`: the least positive integer `m` separating `c^(k(k-1)/2)`, `k = 1..n`. -/
noncomputable def D (c : ℤ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Separates c n m}

/-- A392732(n) = `D(2,n)`. -/
noncomputable def a (n : ℕ) : ℕ := D 2 n

/-- `E(c) = {n > 0 : D(c,n) is not prime}`. -/
def E (c : ℤ) : Set ℕ := {n | 0 < n ∧ ¬ (D c n).Prime}

theorem main :
    (∀ c : ℤ, 1 < |c| →
      Filter.Tendsto (fun n : ℕ => (D c n : ℝ) / n) Filter.atTop (nhds 4)) ∧
    (∀ c : ℤ, 1 < |c| → ¬ c % 8 = 3 → ¬ (-c) % 8 = 3 →
      ∀ n : ℕ, (c.natAbs + 1 < n) → (D c n).Prime) ∧
    (∀ c : ℤ, (c % 8 = 3 ∨ (-c) % 8 = 3) →
      Set.Infinite {d : ℕ | (∃ j : ℕ, d = 2 ^ j) ∧ ∃ n : ℕ, 0 < n ∧ D c n = d}) ∧
    (E 2 = {1, 3} ∧ E (-2) = {1, 3} ∧ E 4 = {1, 3} ∧ E 6 = {1, 3} ∧ E (-6) = {1, 3} ∧
      E (-4) = {1, 5} ∧ E 7 = {1, 2} ∧
      E (-7) = {1} ∧ E 8 = {1} ∧ E (-8) = {1} ∧ E 9 = {1} ∧ E (-9) = {1} ∧
      E 10 = {1, 3, 4, 5} ∧ E (-10) = {1, 3, 4}) := by
  sorry

end OMA.S_oeis_a392732
