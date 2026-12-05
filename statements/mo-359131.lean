import Mathlib

/-!
# Sums of k distinct integers whose totients are k-th powers

Source: https://mathoverflow.net/questions/359131
Credit: @jarrettbranch

The question: *Is it true that for each positive integer k large integers n can be written as
n_1 + … + n_k with n_1, …, n_k distinct positive integers such that φ(n_1), …, φ(n_k) are k-th
powers?* (Z.-W. Sun's conjecture, OEIS A237123; e.g. `101 = 1 + 15 + 85`.)

Conventions:
* The distinct summands form a `Finset` of size `k`; `x^k` ranges over natural numbers `x`, since
  `φ ≥ 1` is positive.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_359131

/-- The question of mo-359131, in the affirmative. -/
theorem main : ∀ k : ℕ, 0 < k → ∃ s : ℕ, ∀ n : ℕ, s ≤ n → ∃ S : Finset ℕ, S.card = k ∧
    0 ∉ S ∧ S.sum id = n ∧ ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k := by
  sorry

end OMA.S_mo_359131
