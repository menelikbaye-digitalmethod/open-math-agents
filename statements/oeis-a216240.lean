import Mathlib

/-!
# OEIS A216240: counting function of the sieve composites exceeds pi(x)

Source: https://oeis.org/A216240
Credit: @max-otc

Claim: there is x0 such that for all x ≥ x0, the number of terms a(n) ≤ x is greater than pi(x).
Conventions: the sieve starts with the list 2,3,4,.... At step k (k = 0,1,...) the chosen number is the (2k+1)-th element of the current list (so 2, 5, 9, 13, ...). All its proper multiples are removed. The terms are the composite numbers that are never removed.
-/

namespace OMA.S_oeis_a216240

open Classical

/-- Remaining set after k sieve steps; step k removes the proper multiples of the element at 0-indexed position 2k of the current list. -/
noncomputable def L : ℕ → Set ℕ
  | 0 => {n | 2 ≤ n}
  | k + 1 => {n | n ∈ L k ∧ (n = Nat.nth (fun m => m ∈ L k) (2 * k) ∨ ¬ (Nat.nth (fun m => m ∈ L k) (2 * k) ∣ n))}

/-- The sequence terms: composite numbers surviving every step. -/
def A (n : ℕ) : Prop := ¬ n.Prime ∧ ∀ k, n ∈ L k

theorem main : ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
    Nat.primeCounting x < Set.ncard {n : ℕ | n ≤ x ∧ A n} := by
  sorry

end OMA.S_oeis_a216240
