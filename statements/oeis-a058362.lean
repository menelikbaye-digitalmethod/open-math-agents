import Mathlib

/-!
# A058362: Initial primes of sets of 6 consecutive primes in arithmetic progression.

Source: https://oeis.org/A058362
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A058362 (Harvey Dubner (harvey(AT)dubner.com), Dec 18
2000), second comment: It is conjectured that there exist arbitrarily long sequences of
consecutive primes in arithmetic progression.

Conventions:
* The sequence has offset 1 (data 121174811, 1128318991, 2201579179, 2715239543, 2840465567,
  3510848161, 3688067693, 3893783651, 5089850089, 5825680093, 6649068043, 6778294049, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* L consecutive primes in arithmetic progression are prime(k), prime(k+1), ..., prime(k+L-1) with
  prime(k+i) = prime(k) + i*d for some common difference d and all i < L. Arbitrarily long says
  that such a run exists for every length L.
-/

namespace OMA.S_oeis_a058362

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A058362. -/
theorem main : ∀ L : ℕ, ∃ k d : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i < L → pr (k + i) = pr k + i * d := by
  sorry

end OMA.S_oeis_a058362
