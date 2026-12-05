import Mathlib

/-!
# OEIS A372648: least k for which A237196(k) = n

Source: https://oeis.org/A372648
Credit: Sudharsan Rajendiran

A372648(n) (offset 1) is the least `k` for which A237196(k) = n, i.e. the first `k` such that
`prime(k)` plus the product of the first `n` primes other than `prime(k)` is composite, while for
`j < n`, `prime(k)` plus the product of the first `j` primes other than `prime(k)` is prime.
The entry states that Dickson's conjecture implies that `a(n)` should exist for every `n`; we state
this existence claim: for every `n >= 1` some `k` has A237196(k) = n.

Conventions: `prime(k) = Nat.nth Nat.Prime (k - 1)` for `k >= 1`. The product of the first `j`
primes other than `prime(k)` uses `Nat.nth` of the predicate `fun p => p.Prime ∧ p ≠ prime k`.
A237196(k) is the least `j >= 1` for which `prime(k)` plus this product is not prime (the sum is at
least 3, so not prime means composite). We checked numerically that this reproduces the data of
A237196 and the terms `a(1), ..., a(9)` and `a(11) = 8396` of A372648.
-/

namespace OMA.S_oeis_a372648

/-- The `k`-th prime, 1-indexed. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The product of the first `j` primes other than `prime k`. -/
noncomputable def Q (k j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, Nat.nth (fun p => p.Prime ∧ p ≠ prime k) i

/-- A237196(k): the least `j >= 1` with `Q k j + prime k` composite. -/
noncomputable def A237196 (k : ℕ) : ℕ := sInf {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  sorry

end OMA.S_oeis_a372648
