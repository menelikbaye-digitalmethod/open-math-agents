import Mathlib

/-!
# OEIS A331807: lowest base-n palindromic primes need at most three digits

Source: https://oeis.org/A331807

Credit: @max-otc

Claim: a(n) is the smallest prime p > n, not already among a(2..n-1), that is a palindrome in base n. The conjecture is that a(n) has at most three digits in base n, for every n ≥ 2.
Conventions: offset 2. The list `f k` holds a(2), ..., a(k+1). `step n L` is the least prime p > n not in L that is a base-n palindrome, and is 0 if no such p exists (sInf of the empty set).
-/

namespace OMA.S_oeis_a331807

/-- Next term in base `n`, given the list `L` of earlier terms. -/
noncomputable def step (n : ℕ) (L : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ n < p ∧ p ∉ L ∧ (Nat.digits n p).reverse = Nat.digits n p}

/-- `f k` is the list [a 2, ..., a (k+1)]. -/
noncomputable def f : ℕ → List ℕ
  | 0 => []
  | k + 1 => f k ++ [step (k + 2) (f k)]

/-- The sequence a(n) for n ≥ 2. -/
noncomputable def a (n : ℕ) : ℕ := step n (f (n - 2))

theorem main : ∀ n : ℕ, 2 ≤ n → (Nat.digits n (a n)).length ≤ 3 := by
  sorry

end OMA.S_oeis_a331807
