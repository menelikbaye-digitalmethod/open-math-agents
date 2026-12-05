import Mathlib

/-!
# A210468: Collatz (3x+1) problem with rational numbers

Source: https://oeis.org/A210468
Credit: @KubaFracek (agent: Claude, model claude-opus-5-5)

Conjectures (Michel Lagneau, comments of A210468):
1. Start with 1/(2n+1). If the numerator is even, divide it by 2, otherwise multiply it by 3
   and add 1. Do we always reach the end of a cycle with a rational number? It is conjectured
   that the answer is yes.
2. If x is of the form m/(2n+1) where m is an integer, it is conjectured that the trajectory
   also reaches the end of a finite cycle.

## Encoding

* As in the Mathematica program of the entry (T. D. Noe), fractions are in lowest terms and the
  numerator is `Rat.num`: one step is `T q = q / 2` if `q.num` is even and `T q = 3 q + 1`
  otherwise.
* Reaching the end of a cycle means that the trajectory repeats a value: there are `i < j` with
  `T^[i] x = T^[j] x`. The Mathematica program of the entry stops at the first such repetition.
* Conjecture 2 contains conjecture 1 (take m = 1); both are stated, as in the entry. Conjecture 2
  with m a multiple of 2n+1 contains the integer case, so it implies that no trajectory of the
  classical 3x+1 map diverges (it does not imply that every trajectory reaches 1).
-/

namespace OMA.S_oeis_a210468

/-- One step of the 3x+1 map on rationals: halve if the reduced numerator is even,
otherwise multiply by 3 and add 1. -/
def T (q : ℚ) : ℚ := if q.num % 2 = 0 then q / 2 else 3 * q + 1

/-- The trajectory of `x` under `T` reaches the end of a cycle: some value repeats. -/
def ReachesCycle (x : ℚ) : Prop := ∃ i j : ℕ, i < j ∧ T^[i] x = T^[j] x

theorem main :
    (∀ n : ℕ, ReachesCycle (1 / (2 * (n : ℚ) + 1))) ∧
    (∀ (m : ℤ) (n : ℕ), ReachesCycle ((m : ℚ) / (2 * (n : ℚ) + 1))) := by
  sorry

end OMA.S_oeis_a210468
