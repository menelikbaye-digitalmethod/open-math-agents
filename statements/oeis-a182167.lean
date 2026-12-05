import Mathlib

/-!
# A182167: min(Fibonacci(n) mod n, n - Fibonacci(n) mod n).

Source: https://oeis.org/A182167
Credit: @journeyseeker29-dotcom

The sequence is defined by a(n) = min(F(n) mod n, n - (F(n) mod n)), where F is
the Fibonacci sequence (offset 1). The entry conjectures that the most frequent
values of a are the Fibonacci numbers 0, 1, 2, 3, 5, 8, 13, 21, 34, ....

This is formalised as: any value whose limiting upper frequency (the limsup of
its counting function divided by N) is maximal among all values must be a
Fibonacci number. The list in the source is the set of Fibonacci numbers
(including 0), not a ranking by frequency, so the claim is not that every
Fibonacci number attains the same maximal frequency.
-/

namespace OMA.S_oeis_a182167

/-- a(n) = min(F(n) mod n, n - (F(n) mod n)), for n > 0. -/
def a (n : ℕ) : ℕ :=
  min (Nat.fib n % n) (n - Nat.fib n % n)

/-- The number of indices 1, ..., N at which a takes the value k. -/
def freq (k N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => a n = k)).card

/-- The most frequent values of a are Fibonacci numbers. -/
theorem main :
    ∀ k : ℕ,
      (∀ m : ℕ,
        Filter.limsup (fun N : ℕ => (freq k (N + 1) : ℝ) / (N + 1)) Filter.atTop ≥
          Filter.limsup (fun N : ℕ => (freq m (N + 1) : ℝ) / (N + 1)) Filter.atTop) →
        ∃ i : ℕ, k = Nat.fib i := by
  sorry

end OMA.S_oeis_a182167
