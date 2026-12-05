import Mathlib

/-!
# A244290: Smallest prime a(n) = x^2 + y^2 such that c^2 + d^2 = A002313(n) and c*x + d*y = 1, where c,d,x,y are integers.

Source: https://oeis.org/A244290
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A244290 (Thomas Ordowski, Jun 27 2014): Conjecture:
a(n) < A002313(n)^2 for n > 1.

Conventions:
* The sequence has offset 1 (data 5, 2, 2, 53, 5, 173, 2, 17, 2, 29, 13, 5, ...).
* A002313(n) is the n-th prime that is 2 or congruent to 1 modulo 4, `Nat.nth` (0-indexed) of this
  predicate at n - 1 (helper `P`). a(n) is the least prime q = x^2 + y^2 with c^2 + d^2 =
  A002313(n) and c*x + d*y = 1 for integers c, d, x, y (equations in `ℤ`); a(n) < A002313(n)^2
  says that some such prime q is below A002313(n)^2.
-/

namespace OMA.S_oeis_a244290

/-- A002313(n): the n-th prime p with p = 2 or p = 1 (mod 4). -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ (p = 2 ∨ p % 4 = 1)) (n - 1)

/-- The conjecture recorded in A244290. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ q : ℕ, q.Prime ∧ q < P n ^ 2 ∧ ∃ c d x y : ℤ, (q : ℤ) =
    x ^ 2 + y ^ 2 ∧
    c ^ 2 + d ^ 2 = (P n : ℤ) ∧ c * x + d * y = 1 := by
  sorry

end OMA.S_oeis_a244290
