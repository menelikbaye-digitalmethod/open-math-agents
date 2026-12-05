import Mathlib

/-!
# A292794: lcm of Fibonacci numbers belongs to the sequence

Source: https://oeis.org/A292794

Credit: @max-otc

Conjecture: for n ≥ 4, A035105(n) = lcm(F_1, ..., F_n) is a member of A292794, i.e. for all k > 1 it is not congruent to F(k) modulo F(k+1).
Conventions: A035105 has offset 1 and is defined as the lcm of F_1..F_n using Mathlib's Nat.fib. Membership in A292794 is stated directly as the congruence condition for all k ≥ 2.
-/

namespace OMA.S_oeis_a292794

/-- A035105(n): the lcm of the Fibonacci numbers F_1, ..., F_n. -/
def fibLcm (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm Nat.fib

/-- Membership in A292794: m is not congruent to F(k) mod F(k+1) for every k > 1. -/
def InA292794 (m : ℕ) : Prop := ∀ k : ℕ, 2 ≤ k → ¬ (m ≡ Nat.fib k [MOD Nat.fib (k + 1)])

theorem main : ∀ n : ℕ, 4 ≤ n → InA292794 (fibLcm n) := by
  sorry

end OMA.S_oeis_a292794
