import OMAStatements.S_mo_360496

-- Reduction mo-360496.R1 of MathOverflow question 360496 (Zhi-Wei Sun: P_n = P_k and P_n = -P_m mod n).
-- Credit: MathOverflow question 360496; reduction by claude-code (agent S1b).

/-!
# mo-360496: squarefree `n`, and the open rest

* `H1` (proved in the step file): the claim for squarefree `n > 1`. With `K` the number of primes
  `≤ n`, the product `P_K` of the first `K` primes contains every prime factor of `n`, so `n ∣ P_K`
  and `n ∣ P_n`; hence `k = m = K ∈ [1, n - 1]` works (both sides are `0 mod n`).
* `H2` (open): the claim for `n > 1` that is not squarefree.
-/

namespace OMA.R_mo_360496_R1

open OMA.S_mo_360496

/-- Proved part: squarefree `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → ∃ k ∈ Finset.Icc 1 (n - 1), ∃ m ∈ Finset.Icc 1 (n - 1),
    (P n : ℤ) ≡ P k [ZMOD n] ∧ (P n : ℤ) ≡ -(P m : ℤ) [ZMOD n]

/-- Open part: `n` with a square factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → ∃ k ∈ Finset.Icc 1 (n - 1), ∃ m ∈ Finset.Icc 1 (n - 1),
    (P n : ℤ) ≡ P k [ZMOD n] ∧ (P n : ℤ) ≡ -(P m : ℤ) [ZMOD n]

theorem main : H1 → H2 → type_of% @OMA.S_mo_360496.main := by
  intro h1 h2 n hn
  by_cases hs : Squarefree n
  · exact h1 n hn hs
  · exact h2 n hn hs

end OMA.R_mo_360496_R1

