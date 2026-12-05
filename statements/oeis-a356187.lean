import Mathlib

/-!
# A356187: Number of permutations f of {1,...,n} with f(1) = 1 such that those k*f(k) + 1 (k = 1..n) are n distinct primes.

Source: https://oeis.org/A356187
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A356187 (Zhi-Wei Sun, Jul 28 2022), first sentence:
Conjecture: a(n) > 0 except for n = 3,4,5.

Conventions:
* The sequence has offset 1 (data 1, 1, 0, 0, 0, 2, 2, 6, 4, 24, 6, 162, ...).
* A permutation f of {1,...,n} is rendered as a permutation σ of `Fin n` with f(k+1) = σ(k) + 1
  for k = 0..n-1; f(1) = 1 becomes σ(0) = 0 (stated for every k with value 0). The numbers k*f(k)
  + 1 become (k+1)*(σ k + 1) + 1; `n distinct primes` says that each is prime and that k ->
  (k+1)*(σ k + 1) + 1 is injective.
* a(n) > 0 says that such a permutation exists; the range is n >= 1 (the offset). Only the first
  sentence is formalized.
-/

namespace OMA.S_oeis_a356187

/-- The conjecture recorded in A356187. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 4 → n ≠ 5 → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, ((k.val + 1) * ((σ k).val + 1) + 1).Prime) ∧
    Function.Injective (fun k : Fin n => (k.val + 1) * ((σ k).val + 1) + 1) := by
  sorry

end OMA.S_oeis_a356187
