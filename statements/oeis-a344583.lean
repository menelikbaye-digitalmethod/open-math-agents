import Mathlib

/-!
# A344583: Let f(k) = k/2 if k is even, otherwise (3*k+2*a(n)+1)/2, a(n) is the smallest integer greater than -1, where n = f^j(n) for j > 0 exists. f^j(n) means j times recursion into f(n).

Source: https://oeis.org/A344583
Credit: @sobrien032

The sequence is due to Thomas Scheuerle (2021). The OEIS offset 0,5 gives first index 0.
For a fixed nonnegative integer parameter c, the map f c sends an even natural k to k/2
and an odd natural k to (3*k + 2*c + 1)/2. The division is exact in each branch.
A parameter c is admissible for n if its map returns n to n after j > 0 iterations,
with the same c throughout. The term a(n) is the least admissible c. The admissible
set contains a parameter for every n. Zero is fixed for c = 0. For n > 0 with odd part u, the choice
c = 2*n - (3*u+1)/2 is nonnegative and takes u to 2*n. The orbit thus returns to n
after its initial halvings to u, the step to 2*n, and one more halving.

Collatz means that each positive natural reaches 1. We use the shortcut map f 0,
whose odd step combines 3*k+1 with the next halving. The skipped values are even
and at least 4, so the shortcut and ordinary maps reach 1 from the same starts.
The sequence includes index 0, which is outside the Collatz hypothesis.

The conjecture: "If Collatz conjecture is true, the only zeros in this sequence are a(0), a(1) and a(2)."
The entry also suggests extending the scaling formula (a(3*n)-1)/a(n) = 3 to fractional indices.
-/

namespace OMA.S_oeis_a344583

/-- The iteration map for a fixed parameter c. -/
def f (c k : ℕ) : ℕ :=
  if k % 2 = 0 then k / 2 else (3 * k + 2 * c + 1) / 2

/-- The map with parameter c returns to n after a strictly positive number of steps. -/
def returns (c n : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ Function.IsPeriodicPt (f c) j n

/-- A344583(n), the minimum of the nonempty set of returning parameters. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {c : ℕ | returns c n}

/-- Every positive starting value reaches 1 under the shortcut Collatz map. -/
def collatz : Prop :=
  ∀ n : ℕ, 0 < n → ∃ j : ℕ, (f 0)^[j] n = 1

theorem main : collatz → ∀ n : ℕ, a n = 0 ↔ n = 0 ∨ n = 1 ∨ n = 2 := by
  sorry

end OMA.S_oeis_a344583
