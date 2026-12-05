import Mathlib

/-!
# Proof of the Infinitude of Odd Primitive Pseudoperfect Numbers

Source: https://mathoverflow.net/questions/136742
Credit: @arealjim

The question asks about the proof of Theorem 3 of Benkoski and Erdős, *On weird and
pseudoperfect numbers*, Math. Comp. 28 (1974), 617-623: there are infinitely many odd
primitive pseudoperfect numbers. This file states that theorem.

Definitions, as the source gives them:
* `n` is pseudoperfect if some sum of distinct proper divisors of `n` equals `n`.
  This is Mathlib's `Nat.Pseudoperfect` (which also asks `0 < n`, ruling out the degenerate
  `n = 0`, whose empty set of proper divisors sums to `0`).
* a pseudoperfect `n` is primitive if no proper divisor of `n` is pseudoperfect.

Note: "primitive pseudoperfect" is also used in the literature (Butske, Jaje, Mayernik) for
`n` with `1/n + ∑_{p ∣ n} 1/p = 1`. That is a different notion; this file follows the
source's definition, which is the one in Benkoski–Erdős and in Erdős Problem 469.
-/

namespace OMA.S_mo_136742

/-- `n` is primitive pseudoperfect: pseudoperfect, and no proper divisor of `n` is. -/
def IsPrimitivePseudoperfect (n : ℕ) : Prop :=
  n.Pseudoperfect ∧ ∀ d ∈ n.properDivisors, ¬ d.Pseudoperfect

/-- There are infinitely many odd primitive pseudoperfect numbers (Benkoski–Erdős 1974,
Theorem 3). -/
theorem main : {n : ℕ | Odd n ∧ IsPrimitivePseudoperfect n}.Infinite := by
  sorry

end OMA.S_mo_136742
