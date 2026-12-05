import Mathlib

/-!
# OEIS A095812: greatest number not divisible by 4 with exactly n partitions into three positive squares

Source: https://oeis.org/A095812
Credit: Sudharsan Rajendiran

A095812(n) is the greatest number, not divisible by 4, having exactly `n` partitions into three
positive squares (offset 1). The entry says that its terms are conjectured values (T. D. Noe, 2004;
the Mathematica program checks numbers up to 10^6, and the b-file by Donovan Johnson is checked up
to 10^8). We state the conjecture for the 34 listed data terms: for each `n = 1, ..., 34` the
listed value `v(n)` is the greatest element of the set of `m` with `4 ∤ m` and exactly `n`
partitions of `m` into three positive squares. In particular this asserts that the set is bounded
above (so the greatest element exists) and that no larger such `m` exists.

Conventions: a partition of `m` into three positive squares is a triple `(x, y, z)` of positive
integers with `x ≤ y ≤ z` and `x^2 + y^2 + z^2 = m`; all entries are at most `m`, so `r m` counts
such triples in `[1, m]^3`. `vals` lists `v(1), ..., v(34)`, and `vals.getD i 0` is `v(i+1)`.
-/

namespace OMA.S_oeis_a095812

/-- The number of partitions of `m` into three positive squares `x^2 + y^2 + z^2`,
`1 ≤ x ≤ y ≤ z`. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)).card

/-- The 34 listed data terms `A095812(1), ..., A095812(34)`. -/
def vals : List ℕ :=
  [793, 1885, 3763, 6307, 13843, 16003, 21547, 34483, 48427, 54763, 85507, 90787, 111763,
    103387, 166147, 137083, 222643, 211843, 289963, 253507, 296587, 319867, 462883, 375523,
    393187, 546067, 502483, 532123, 615883, 590947, 662803, 991027, 703123, 958483]

/-- Conjecture: for `n = 1, ..., 34`, the listed value is the greatest number not divisible by 4
with exactly `n` partitions into three positive squares. -/
theorem main :
    ∀ i : ℕ, i < vals.length →
      IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ r m = i + 1} (vals.getD i 0) := by
  sorry

end OMA.S_oeis_a095812
