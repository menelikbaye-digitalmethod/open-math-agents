import Mathlib

/-!
# A389880: Number of permutations f of {1,...,n} with f(1) = 1 such that k*f(k) (k = 1..n) are distinct practical numbers.

Source: https://oeis.org/A389880
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A389880 (Zhi-Wei Sun, Nov 15 2025): Conjecture: a(n) >
0 except for n = 3, 5, 7.

Conventions:
* The sequence has offset 1 (data 1, 1, 0, 2, 0, 4, 0, 44, 24, 106, 4, 1096, ...).
* A permutation f of {1,...,n} is rendered as a permutation σ of `Fin n` with f(k+1) = σ(k) + 1
  for k = 0..n-1; f(1) = 1 becomes σ(0) = 0 (stated for every k with value 0). The numbers k*f(k)
  become (k+1)*(σ k + 1); `distinct practical numbers` says that each is practical and that k ->
  (k+1)*(σ k + 1) is injective.
* A positive integer m is practical (A005153) if every natural number k <= sigma(m) is a sum of
  distinct divisors of m; this is the helper `Practical`, where sigma(m) is the sum over
  `Nat.divisors m` and a sum of distinct divisors is the sum over a subset of `Nat.divisors m`. 0
  is not practical.
* a(n) > 0 says that such a permutation exists; the range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a389880

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- The conjecture recorded in A389880. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 5 → n ≠ 7 → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 0) ∧
    (∀ k : Fin n, Practical ((k.val + 1) * ((σ k).val + 1))) ∧
    Function.Injective (fun k : Fin n => (k.val + 1) * ((σ k).val + 1)) := by
  sorry

end OMA.S_oeis_a389880
