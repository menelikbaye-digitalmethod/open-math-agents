import Mathlib

/-!
# A356446: Number of permutations f of {1,...,n} with f(1) = 2 and f(2) = 1 such that the numbers f(k)*f(k+1) (0 < k < n) are distinct and Sum_{k=1..n-1} 1/(f(k)*f(k+1)) = 1.

Source: https://oeis.org/A356446
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A356446 (Zhi-Wei Sun, Aug 07 2022): Conjecture: a(n) >
0 for all n > 5.

Conventions:
* The sequence has offset 2 (data 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 11, 7, ...).
* A permutation f of {1,...,n} is rendered as a permutation σ of `Fin n` with f(k+1) = σ(k) + 1
  for k = 0..n-1; f(1) = 2 and f(2) = 1 become σ(0) = 1 and σ(1) = 0 (stated for the positions
  with value 0 and 1). The products f(k)*f(k+1) for 0 < k < n become g σ i = (σ i + 1)*(σ (i+1) +
  1) for i + 1 < n; `distinct` says that g σ is injective on these i (`Set.InjOn` on `Finset.range
  (n - 1)`), and the sum of the reciprocals is taken in `ℚ` over the same range.
* a(n) > 0 says that such a permutation exists.
-/

namespace OMA.S_oeis_a356446

/-- f(i+1)*f(i+2) for the permutation f(k+1) = σ(k) + 1 (junk value 0 outside the range). -/
def g {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i + 1 < n then
    ((σ ⟨i, by omega⟩).val + 1) * ((σ ⟨i + 1, h⟩).val + 1)
  else 0

/-- The conjecture recorded in A356446. -/
theorem main : ∀ n : ℕ, 5 < n → ∃ σ : Equiv.Perm (Fin n),
    (∀ k : Fin n, k.val = 0 → (σ k).val = 1) ∧ (∀ k : Fin n, k.val = 1 → (σ k).val = 0) ∧
    Set.InjOn (g σ) (Finset.range (n - 1) : Set ℕ) ∧
    ∑ i ∈ Finset.range (n - 1), (1 : ℚ) / g σ i = 1 := by
  sorry

end OMA.S_oeis_a356446
