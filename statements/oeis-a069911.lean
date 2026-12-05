import Mathlib

/-!
# OEIS A069911: Slater's product and the inverse of the A035457 series

Source: https://oeis.org/A069911
A069911 is the expansion of `∏_{i ∈ A069909} 1/(1 - x^i)` (offset 0): 1, 1, 1, 1, 2, 2, 3, 4, 5,
6, 8, 9, 12, ... Here A069909 lists the numbers congruent to `±1, ±4, ±6, ±7` modulo 16, and
A035457(m) is the number of partitions of `m` into parts of the form `4k + 2` (offset 0: 1, 0, 1,
0, 1, 0, 2, 0, 2, ...). Conjecture (George Beck, Aug 19 2017): let `b(k)` be the convolution
inverse of A035457, `k = 1, 2, 3, ...`; then `a(n) = -b(4n+3)`, `n = 0, 1, 2, 3, ...`.

Conventions. `a(n)`, the coefficient of `x^n` in the product, is the number of partitions of `n`
whose parts (repetitions allowed) all lie in A069909. The convolution inverse of A035457 is the
power series `1/G(x)`, `G(x) = ∑_{m ≥ 0} A035457(m) x^m`, which exists since `A035457(0) = 1`;
it is taken over `ℚ` (its coefficients are integers). Its terms are indexed from `k = 1`, as in
the conjecture, so `b(k)` is the coefficient of `x^(k-1)`. Indexing from `k = 0` instead would make
every `b(4n+3)` zero, since `G` has only even powers of `x`, against `a(0) = 1`. The definitions
reproduce the listed terms of A069911, A069909 and A035457 (Python; the Lean definitions of `a`
and `a035457` evaluated for `n ≤ 12`), and `a(n) = -b(4n+3)` holds for `n ≤ 400` (Python check of
the partition counts and of the inverse series).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a069911

/-- A069911: the coefficient of `x^n` in `∏_{i ∈ A069909} 1/(1 - x^i)`, that is, the number of
partitions of `n` whose parts are all congruent to `±1, ±4, ±6, ±7` modulo `16`. -/
def a (n : ℕ) : ℕ :=
  (Nat.Partition.restricted n fun i => i % 16 ∈ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)).card

/-- A035457: the number of partitions of `m` into parts of the form `4k + 2`. -/
def a035457 (m : ℕ) : ℕ :=
  (Nat.Partition.restricted m fun i => i % 4 = 2).card

/-- The convolution inverse of A035457, indexed from `k = 1`: `b(k)` is the coefficient of
`x^(k-1)` in `1 / ∑_{m ≥ 0} A035457(m) x^m`. -/
noncomputable def b (k : ℕ) : ℚ :=
  PowerSeries.coeff (k - 1) ((PowerSeries.mk fun m => (a035457 m : ℚ))⁻¹)

theorem main : ∀ n : ℕ, (a n : ℚ) = -b (4 * n + 3) := by
  sorry

end OMA.S_oeis_a069911
