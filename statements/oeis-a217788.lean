import Mathlib

/-!
# A217788: Least integer s > p_n such that sum_{k=1}^n p_k*s^(n-k) (the number [p_1,...,p_n] in base s) is prime, where p_k denotes the k-th prime.

Source: https://oeis.org/A217788
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A217788 (Zhi-Wei Sun, Mar 25 2013): Conjecture: For any
integers n >= m > 0, there are infinitely many positive integers s > p_n such that the number
sum_{k=m}^n p_k*s^{n-k} (i.e., [p_m,...,p_n] in base s) is prime; moreover the smallest such an
integer s (denoted by s(m,n)) does not exceed (n+1)*(m+n+1).

Conventions:
* The sequence has offset 1 (data 3, 4, 8, 9, 16, 15, 72, 37, 30, 54, 54, 54, ...).
* p_k is the k-th prime with p_1 = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth Nat.Prime 0
  = 2`), p_k is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below is p_k.
* The number [p_m,...,p_n] in base s is the helper `v m n s`. The second assertion says that some
  s > p_n with s <= (n+1)*(m+n+1) makes it prime. The terms of the sequence are s(1,n).
-/

namespace OMA.S_oeis_a217788

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The number [p_m, ..., p_n] in base s. -/
noncomputable def v (m n s : ℕ) : ℕ := ∑ k ∈ Finset.Icc m n, pr k * s ^ (n - k)

/-- The conjecture recorded in A217788. -/
theorem main : ∀ m n : ℕ, 0 < m → m ≤ n → Set.Infinite {s : ℕ | pr n < s ∧ (v m n s).Prime} ∧
    ∃ s : ℕ, pr n < s ∧ s ≤ (n + 1) * (m + n + 1) ∧ (v m n s).Prime := by
  sorry

end OMA.S_oeis_a217788
