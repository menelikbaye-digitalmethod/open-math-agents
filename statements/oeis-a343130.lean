import Mathlib

/-!
# A343130: Number of permutations tau of {1,...,n} with tau(1) = 1 and tau(2) = 2 such that Product_{k=1..n} k^tau(k) = (p-1)^3 for some prime p.

Source: https://oeis.org/A343130
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A343130 (Zhi-Wei Sun, Apr 05 2021), Conjecture 1:
Conjecture 1: a(n) > 0 for all n > 5.

Conventions:
* The sequence has offset 2 (data 0, 0, 0, 0, 1, 3, 2, 27, 44, 154, 1687, 2925, ...).
* A permutation tau of {1,...,n} is rendered as a permutation σ of `Fin n` with tau(k+1) = σ(k) +
  1 for k = 0..n-1; tau(1) = 1 and tau(2) = 2 become σ(0) = 0 and σ(1) = 1 (stated for the
  positions with values 0 and 1). The product Product_(k=1..n) k^tau(k) is the product over `Fin
  n` of (k+1)^(σ k + 1); a(n) > 0 says that for some such σ the product equals (p-1)^3 with p
  prime (p - 1 is not truncated since p >= 2).
-/

namespace OMA.S_oeis_a343130

/-- The conjecture recorded in A343130. -/
theorem main : ∀ n : ℕ, 5 < n → ∃ σ : Equiv.Perm (Fin n), (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, k.val = 1 → (σ k).val = 1) ∧
    ∃ p : ℕ, p.Prime ∧ ∏ k : Fin n, (k.val + 1) ^ ((σ k).val + 1) = (p - 1) ^ 3 := by
  sorry

end OMA.S_oeis_a343130
