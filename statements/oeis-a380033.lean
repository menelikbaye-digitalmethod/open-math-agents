import Mathlib

/-!
# OEIS A380033: numbers that set records in A380032

Source: https://oeis.org/A380033
Credit: Sudharsan Rajendiran

A380032 gives, for `k` in A126706 (numbers that are neither squarefree nor prime powers), the
number of pairs `(d, k/d)` with `d ∣ k`, `d < k/d`, `gcd(d, k/d) > 1`, `d ∣ k/d` but `rad(k/d)`
does not divide `d`. A380033 lists the numbers `k` (in A126706) that set records in A380032. The
entry states two conjectures:
1. almost all terms are powerful squares; only `12`, `720` and `2880` are not powerful;
2. `36`, `900` and `44100` are the only squares of primorials in the sequence.
We state, as a conjunction: every term other than `12`, `720`, `2880` is a square (hence
powerful), and every term that is the square of a primorial is `36`, `900` or `44100`.

Conventions: `rad n` is the product of the prime factors of `n`; a record is a `k` in A126706
whose count exceeds the count of every smaller member of A126706; the primorials are
`primorial m` (the product of the primes `≤ m`).
-/

namespace OMA.S_oeis_a380033

/-- The radical of `n`: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Membership in A126706: a positive integer neither squarefree nor a prime power. -/
def InA126706 (k : ℕ) : Prop := 0 < k ∧ ¬ Squarefree k ∧ ¬ IsPrimePow k

/-- The count of A380032 at `k`. -/
def f (k : ℕ) : ℕ :=
  (k.divisors.filter (fun d => d < k / d ∧ 1 < Nat.gcd d (k / d) ∧ d ∣ k / d ∧
    ¬ rad (k / d) ∣ d)).card

/-- `k` is a term of A380033: a member of A126706 setting a record of `f` among them. -/
def IsRecord (k : ℕ) : Prop :=
  InA126706 k ∧ ∀ j, j < k → InA126706 j → f j < f k

theorem main :
    (∀ k : ℕ, IsRecord k → k ≠ 12 → k ≠ 720 → k ≠ 2880 → IsSquare k) ∧
      (∀ m : ℕ, IsRecord (primorial m ^ 2) → primorial m ^ 2 ∈ ({36, 900, 44100} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a380033
