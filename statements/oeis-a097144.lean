import Mathlib

/-!
# OEIS A097144

Sources: https://oeis.org/A097144 and https://oeis.org/A097143
Credit: @moriwaka

The published comment explicitly conjectures that A097144(n) / A097143(n)
tends to one. Its trailing notation after the equivalence symbol is incomplete,
so the statement formalizes the limit as written.

Both sequences use offset 1. The initial value 2 and the Jacobi symbol test
follow the program in A097143. A097144 lists the unused primes in increasing
order.
-/

namespace OMA.S_oeis_a097144

/-- A097143 chooses the least larger prime for which the index is a nonzero
quadratic residue. The initial value is prescribed separately. -/
noncomputable def chosenPrime : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => sInf {p : ℕ | p.Prime ∧ chosenPrime (n + 1) < p ∧ jacobiSym (n + 2 : ℕ) p = 1}

/-- A097144 is the increasing list of primes omitted by A097143. -/
noncomputable def omittedPrime (n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ p ∉ Set.range chosenPrime) (n - 1)

open Filter Topology in
theorem main : Tendsto (fun n : ℕ => (omittedPrime n : ℝ) / chosenPrime n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a097144
