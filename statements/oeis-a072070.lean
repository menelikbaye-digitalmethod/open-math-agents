import Mathlib

/-!
# A072070: solutions of 4x^2 + y^2 + 8z^2 = n and the converse of Tunnell's theorem (even case)

Source: https://oeis.org/A072070
Credit: @ColeBallard

A072070(n) (offset 0) is the number of integer solutions of `4x^2 + y^2 + 8z^2 = n`, and A072071(n)
counts the solutions of `4x^2 + y^2 + 32z^2 = n`. The entry says: "Assuming the Birch and
Swinnerton-Dyer conjecture, the even number 2n is a congruent number if it is squarefree and
a(n) = 2 A072071(n)." (Halving Tunnell's even-case forms `8x^2 + 2y^2 + 16z^2 = 2n` and
`8x^2 + 2y^2 + 64z^2 = 2n` gives these two forms.) The other direction (a squarefree even congruent
number `2n` satisfies `a(n) = 2 A072071(n)`) is Tunnell's theorem (1983); the direction quoted here
is open in general (it follows from BSD). It is the even half of the statement in
statements/oeis-a003273.lean, whose definitions are reused.

The definitions of `a` and `b` agree with the OEIS b-files of A072070 and A072071 for n = 0..10000,
and for every squarefree even `k < 10000` the condition `a (k/2) = 2 b (k/2)` holds exactly when `k`
is in the b-file of A003273 (congruent numbers).
-/

namespace OMA.S_oeis_a072070

/-- `k` is a congruent number: the area of a right triangle with rational sides. -/
def IsCongruent (k : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = k

/-- The number of integer triples `(x, y, z)` with `m = p x^2 + q y^2 + r z^2`, counted in the box
`[-m, m]^3` (coordinate `i - m` for `0 ≤ i ≤ 2m`), which contains all of them when `p, q, r ≥ 1`. -/
def reps (m p q r : ℕ) : ℕ :=
  ((Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)).filter
    fun t => (p : ℤ) * ((t.1 : ℤ) - m) ^ 2 + q * ((t.2.1 : ℤ) - m) ^ 2 +
      r * ((t.2.2 : ℤ) - m) ^ 2 = m).card

/-- A072070(n): solutions of `4x^2 + y^2 + 8z^2 = n`. -/
def a (n : ℕ) : ℕ := reps n 4 1 8

/-- A072071(n): solutions of `4x^2 + y^2 + 32z^2 = n`. -/
def b (n : ℕ) : ℕ := reps n 4 1 32

/-- The converse of Tunnell's theorem for even numbers, as stated in A072070: if `2n` is
squarefree and `a(n) = 2 A072071(n)`, then `2n` is a congruent number. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Squarefree (2 * n) → a n = 2 * b n →
    IsCongruent (2 * n) := by
  sorry

end OMA.S_oeis_a072070
