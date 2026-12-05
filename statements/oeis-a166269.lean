import Mathlib

/-!
# A166269: Bisection 2n+1 of A166050.

Status: open conjecture (Antti Karttunen, Oct 13 2009).

Source: https://oeis.org/A166269

A166050(n) = Sum_(i=0..(2n+1)) J(i, 12n+7), J the Jacobi symbol (the height at the 1/6 point of the
Jacobi-bridge of 12n+7), and a(n) = A166050(2n+1) (offset 0, data -1, -1, -1, -2, -2, -3, ...).
Conjecture (in the entry): a(n) = -(1/2) * A166271(n), where A166271(n) = A165460(2n+1) (bisection 2n+1 of
A165460) and A165460(n) = Sum_(i=0..(4n+2)) J(i, 12n+7). Stated over ℚ.
-/

namespace OMA.S_oeis_a166269

/-- A166050(n) = Sum_(i=0..(2n+1)) J(i, 12n+7). -/
def A166050 (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 2), jacobiSym (i : ℤ) (12 * n + 7)

/-- A165460(n) = Sum_(i=0..(4n+2)) J(i, 12n+7). -/
def A165460 (n : ℕ) : ℤ := ∑ i ∈ Finset.range (4 * n + 3), jacobiSym (i : ℤ) (12 * n + 7)

/-- a(n) = A166050(2n+1). -/
def a (n : ℕ) : ℤ := A166050 (2 * n + 1)

/-- A166271(n) = A165460(2n+1). -/
def A166271 (n : ℕ) : ℤ := A165460 (2 * n + 1)

theorem main : ∀ n : ℕ, (a n : ℚ) = -(1 / 2) * (A166271 n : ℚ) := by
  sorry

end OMA.S_oeis_a166269
