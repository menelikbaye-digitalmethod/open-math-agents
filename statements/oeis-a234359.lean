import Mathlib

/-!
# A234359: Sun's conjecture on a^phi(k) + a^(phi(n-k)/2) - 1

Source: https://oeis.org/A234359
Credit: @jarrettbranch

A234359: `a(n) = |{2 < k < n-2 : 5^{phi(k)} + 5^{phi(n-k)/2} - 1 is prime}|`. The entry records
Zhi-Wei Sun's conjecture: *For any integer a > 1, there is a positive integer N(a) such that if
n > N(a) then a^{phi(k)} + a^{phi(n-k)/2} - 1 is prime for some 2 < k < n-2. Moreover, we may take
N(2) = N(3) = ... = N(6) = N(8) = 5 and N(7) = 17.*

Conventions:
* `phi` is `Nat.totient`, and `phi(n-k)/2` is natural division (`phi(m)` is even for `m > 2`, and
  `n - k > 2` here).
* `Good a n` says that some `k` with `2 < k < n - 2` makes `a^phi(k) + a^(phi(n-k)/2) - 1` prime.
  `main` is the conjunction of the general statement and the explicit values of `N(a)` for
  `a = 2, ..., 8`.
-/

namespace OMA.S_oeis_a234359

/-- Some `2 < k < n - 2` makes `a^phi(k) + a^(phi(n-k)/2) - 1` prime. -/
def Good (a n : ℕ) : Prop :=
  ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧ (a ^ Nat.totient k + a ^ (Nat.totient (n - k) / 2) - 1).Prime

/-- Sun's conjecture (OEIS A234359). -/
theorem main : (∀ a : ℕ, 1 < a → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → Good a n) ∧
    (∀ a ∈ ({2, 3, 4, 5, 6, 8} : Finset ℕ), ∀ n : ℕ, 5 < n → Good a n) ∧
    (∀ n : ℕ, 17 < n → Good 7 n) := by
  sorry

end OMA.S_oeis_a234359
