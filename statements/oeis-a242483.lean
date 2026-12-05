import Mathlib

/-!
# OEIS A242483: Numbers n with A242481(n) = 2

Source: https://oeis.org/A242483
Credit: Sudharsan Rajendiran

A242481(n) = `((n*(n+1)/2) mod n + sigma(n) mod n + antisigma(n) mod n) / n`, where `sigma(n)` is
the sum of divisors of `n` and `antisigma(n)` (A024816) is the sum of the numbers less than `n` that
do not divide `n`. A242483 lists the `n ≥ 1` with A242481(n) = 2, and A242482 those with
A242481(n) = 1. The entry (Jaroslav Krizek) conjectures that, together with the number 1, A242483
is the complement of A242482 (in the positive integers). We state: for every `n ≥ 1`,
A242481(n) = 1 if and only if neither `n = 1` nor A242481(n) = 2.

Conventions: `antisigma n = ∑` over `k ∈ Finset.range n` with `¬ k ∣ n` of `k` (for `n ≥ 1` this
equals `n(n+1)/2 - sigma(n)`; `k = 0` contributes nothing). All operations are in `ℕ`, with `/`
the floor division (here the numerator is always a multiple of `n`).
-/

namespace OMA.S_oeis_a242483

/-- `sigma n`, the sum of the divisors of `n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- `antisigma n`, the sum of the numbers less than `n` that do not divide `n` (A024816). -/
def antisigma (n : ℕ) : ℕ := ∑ k ∈ (Finset.range n).filter (fun k => ¬ k ∣ n), k

/-- A242481(n). -/
def v (n : ℕ) : ℕ := ((n * (n + 1) / 2) % n + sigma n % n + antisigma n % n) / n

theorem main : ∀ n : ℕ, 1 ≤ n → (v n = 1 ↔ ¬ (n = 1 ∨ v n = 2)) := by
  sorry

end OMA.S_oeis_a242483
