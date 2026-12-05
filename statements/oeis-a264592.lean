import Mathlib

/-!
# A264592: coefficients of the generalized Rogers-Ramanujan series G[5](q)

Source: https://oeis.org/A264592

The entry: let G[1](q) denote the g.f. for A003114 and G[2](q) the g.f. for A003106 (the two
Rogers-Ramanujan identities); for i >= 3 the series G[i](q) are obtained by the recurrence
below, dividing by q^(i-2). The sequence gives the coefficients of G[5](q).
Data: 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, ...

Conjecture (OEIS comment): G[i](q) = 1 + O(q^i) for all i.

Formalization choices:
* A003114(n) is the number of partitions of n into parts congruent to 1 or 4 mod 5, and
  A003106(n) the number of partitions of n into parts congruent to 2 or 3 mod 5 (the OEIS
  definitions of those two entries). G[1] and G[2] are their generating functions in Z[[q]].
* The name of the entry prints the recurrence as G[i] = (G[i-1] - G[i-2])/q^(i-2). With that
  sign G[3] = (G[2] - G[1])/q has constant term -1 and G[4] = (G[3] - G[2])/q^2 is not a power
  series, which contradicts the data. The data of A264591..A264595 (G[4]..G[8]) fit
  G[i] = (G[i-2] - G[i-1])/q^(i-2), which is what is stated here.
* Division by q^(i-2) is performed as a shift of coefficients: the coefficient of q^n in G[i]
  is the coefficient of q^(n+i-2) in G[i-2] - G[i-1]. When the conjecture holds, G[i-2] - G[i-1]
  is divisible by q^(i-2), so the shift is the exact quotient; the conjecture as stated here is
  therefore the conjecture of the entry.
* G[i](q) = 1 + O(q^i) is read as: G[i] = 1 + q^i * R for some power series R, for every i >= 1.
-/

namespace OMA.S_oeis_a264592

open PowerSeries

/-- A003114(n): the number of partitions of `n` into parts congruent to 1 or 4 mod 5. -/
def a003114 (n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun i => i % 5 = 1 ∨ i % 5 = 4)).card

/-- A003106(n): the number of partitions of `n` into parts congruent to 2 or 3 mod 5. -/
def a003106 (n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun i => i % 5 = 2 ∨ i % 5 = 3)).card

/-- The series `G[i](q)` for `i >= 1`; `G 0` is not used. For `i >= 3`,
`G[i] = (G[i-2] - G[i-1]) / q^(i-2)`, the division performed as a coefficient shift. -/
noncomputable def G : ℕ → PowerSeries ℤ
  | 0 => 0
  | 1 => PowerSeries.mk fun n => (a003114 n : ℤ)
  | 2 => PowerSeries.mk fun n => (a003106 n : ℤ)
  | i + 3 => PowerSeries.mk fun n => coeff (n + (i + 1)) (G (i + 1) - G (i + 2))

/-- The OEIS conjecture: `G[i](q) = 1 + O(q^i)` for all `i >= 1`. -/
theorem main : ∀ i : ℕ, 1 ≤ i → ∃ R : PowerSeries ℤ, G i = 1 + X ^ i * R := by
  sorry

end OMA.S_oeis_a264592
