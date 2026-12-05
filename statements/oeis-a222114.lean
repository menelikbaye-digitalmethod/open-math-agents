import Mathlib

/-!
# A222114: Least integer m>1 such that 6*p_k*(p_k-1) (k=1,...,n) are pairwise incongruent modulo m, where p_k denotes the k-th prime.

Source: https://oeis.org/A222114
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A222114 (Zhi-Wei Sun, May 13 2013): Conjecture: For
each n=3,4,...,  a(n) is the first prime p>=p_n dividing none of those p_i+p_j-1 (1<=i<j<=n).

Conventions:
* The sequence has offset 1 (data 2, 5, 5, 13, 19, 29, 31, 37, 37, 37, 61, 61, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* a(n) is the least m > 1 such that k -> 6 p_k (p_k - 1) mod m is injective on 1 <= k <= n
  (`Set.InjOn` on `Set.Icc 1 n`, p_k = prime(k)); the conjecture is stated for every least such m
  (`IsLeast`), which must then be the least prime p >= p_n dividing none of p_i + p_j - 1 (also
  given by `IsLeast`). The subtraction p_i + p_j - 1 is not truncated.
-/

namespace OMA.S_oeis_a222114

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The set whose least element is a(n). -/
def S (n : ℕ) : Set ℕ := {m : ℕ | 1 < m ∧
    Set.InjOn (fun k : ℕ => 6 * pr k * (pr k - 1) % m) (Set.Icc 1 n)}

/-- The conjecture recorded in A222114. -/
theorem main : ∀ n m : ℕ, 3 ≤ n → IsLeast (S n) m →
    IsLeast {p : ℕ | p.Prime ∧ pr n ≤ p ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → ¬ p ∣ pr i + pr j - 1} m := by
  sorry

end OMA.S_oeis_a222114
