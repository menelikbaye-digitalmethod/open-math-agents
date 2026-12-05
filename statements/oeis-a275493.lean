import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# A275493: Number of primitive weird numbers (A002975) below 2^n

Source: https://oeis.org/A275493
Credit: @scipher888

Conjecture (open problem discussed in A275493): There are infinitely many primitive weird
numbers (OEIS A002975).
-/

namespace OMA.S_oeis_a275493

/-- `n` is a weird number (OEIS A006037): `n` is abundant (`∑_{d < n, d | n} d > n`)
and not semiperfect (no subset of its proper divisors sums to `n`). -/
def IsWeird (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d ∧
    ∀ s ∈ n.properDivisors.powerset, ∑ d ∈ s, d ≠ n

/-- `n` is a primitive weird number (OEIS A002975): `n` is weird and has no proper
divisor that is weird. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  IsWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d

theorem main : {n : ℕ | IsPrimitiveWeird n}.Infinite := by
  sorry

end OMA.S_oeis_a275493
