import Mathlib

/-!
# OEIS A109853: a(n) = A109852(2^n)

Source: https://oeis.org/A109853
Credit: Sudharsan Rajendiran

A109852: a(1) = 1, a(2) = 2; for n ≥ 1 and 1 ≤ k < 2^n, a(2^n + k) is the least multiple of
a(2^n - k) not included earlier, and a(2^n) is the least number not included earlier.
A109853(n) = A109852(2^n) (n ≥ 0): 1, 2, 4, 7, 13, 19, 29, ... The entry states three conjectures,
which we state as a conjunction:
(1) A109853(n) is prime if n is not 0 nor 2;
(2) A109853(n) is the (2n-2)nd prime for n > 2 (Robert G. Wilson v, Jun 14 2006);
(3) the union of the values A109852(2^n - 1) and A109852(2^n) is A046022 = {1, 2, 3, 4, 5, 7, 11, ...},
i.e. `1`, `4` and the primes (Robert G. Wilson v, Jun 14 2006).

Conventions: `IsA109852 a` characterizes A109852 on indices `≥ 1` (uniquely, by induction; every
index `≥ 2` is `2^n` or `2^n + k` with `n ≥ 1`, `1 ≤ k < 2^n`); numbers are positive and
being included earlier means equal to `a j` for some `1 ≤ j` below the current index. The `m`-th prime
(1-based) is `Nat.nth Nat.Prime (m - 1)`. In (3), `n ≥ 1` for `2^n - 1` and `n ≥ 0` for `2^n`.
-/

namespace OMA.S_oeis_a109853

/-- `a` is A109852 (on indices `≥ 1`). -/
def IsA109852 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    IsLeast {m : ℕ | 0 < m ∧ ∀ j : ℕ, 1 ≤ j → j < 2 ^ n → a j ≠ m} (a (2 ^ n)) ∧
    ∀ k : ℕ, 1 ≤ k → k < 2 ^ n →
      IsLeast {m : ℕ | 0 < m ∧ a (2 ^ n - k) ∣ m ∧ ∀ j : ℕ, 1 ≤ j → j < 2 ^ n + k → a j ≠ m}
        (a (2 ^ n + k))

theorem main :
    ∀ a : ℕ → ℕ, IsA109852 a →
      (∀ n : ℕ, n ≠ 0 → n ≠ 2 → (a (2 ^ n)).Prime) ∧
      (∀ n : ℕ, 2 < n → a (2 ^ n) = Nat.nth Nat.Prime (2 * n - 3)) ∧
      ({m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a (2 ^ n - 1) = m} ∪ {m : ℕ | ∃ n : ℕ, a (2 ^ n) = m} =
        {m : ℕ | m = 1 ∨ m = 4 ∨ m.Prime}) := by
  sorry

end OMA.S_oeis_a109853
