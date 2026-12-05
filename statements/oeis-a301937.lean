import Mathlib

/-!
# A301937: parity of the smallest number whose Collatz trajectory crosses its start n times

Source: https://oeis.org/A301937
Credit: @max-otc

Claim: if the Collatz conjecture is true, then a(n) ≡ n (mod 2) for all terms a(n) (n ≥ 0).
Conventions: the trajectory of k runs from k until it first reaches 1. A crossing is a step
between consecutive terms that goes strictly from one side of k to the strict other side.
The offset is 0. The conclusion is only required for n for which some k ≥ 1 has exactly n
crossings, i.e. for which a(n) exists.
Not stated here: whether a(n) exists for every n.
-/

namespace OMA.S_oeis_a301937

/-- The Collatz map: n/2 if n is even, 3n+1 if n is odd. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Number of steps for k to first reach 1 (0 if it never does). -/
noncomputable def stop (k : ℕ) : ℕ := sInf {i | collatz^[i] k = 1}

/-- A304030(k): number of times the trajectory of k, up to its first arrival at 1,
crosses its initial value k. -/
noncomputable def crossings (k : ℕ) : ℕ :=
  ((Finset.range (stop k)).filter (fun i =>
    (collatz^[i] k < k ∧ k < collatz^[i+1] k) ∨
    (k < collatz^[i] k ∧ collatz^[i+1] k < k))).card

/-- A301937(n): the smallest k ≥ 1 whose trajectory crosses its initial value exactly n times. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | 0 < k ∧ crossings k = n}

theorem main : (∀ m : ℕ, 0 < m → ∃ i, collatz^[i] m = 1) →
    ∀ n : ℕ, (∃ k, 0 < k ∧ crossings k = n) → a n % 2 = n % 2 := by
  sorry

end OMA.S_oeis_a301937
