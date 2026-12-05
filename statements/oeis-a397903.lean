import Mathlib

/-!
# Recursive prime sums with two or three summands

Source: https://oeis.org/A397903
Conjecture: Yves Debeuret

The first nine primes end at 23. Beyond those primes, existence
of a representation with two or three distinct summands is equivalent
to the minimum being two or three.
-/

namespace OMA.S_oeis_a397903

inductive RecursivePrime : ℕ → Prop
  | two : RecursivePrime 2
  | three : RecursivePrime 3
  | ofSum {p : ℕ} (s : Finset ℕ) (hp : p.Prime) (hs : 2 ≤ s.card)
      (sum_eq : s.sum id = p) (parts : ∀ q ∈ s, RecursivePrime q) : RecursivePrime p

theorem main : ∀ p : ℕ, p.Prime → 23 < p →
    ∃ s : Finset ℕ, (s.card = 2 ∨ s.card = 3) ∧ s.sum id = p ∧
      ∀ q ∈ s, RecursivePrime q := by
  sorry

end OMA.S_oeis_a397903
