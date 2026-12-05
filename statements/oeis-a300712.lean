import Mathlib

/-!
# A300712: representations of n as x^2 + y^2 + z^2 + w^2 with 3x or y a square and x - y twice a square

Source: https://oeis.org/A300712
Credit: @PieLord757

Name: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x,y,z,w nonnegative integers such
that 3*x or y is a square and x - y is twice a square. Offset 0.

Zhi-Wei Sun (2018), in the comments:
  Conjecture: a(n) > 0 for all n >= 0, and a(n) = 1 only for n = 16^k*m with k = 0,1,2,... and
  m = 0, 1, 3, 7, 21, 24, 46, 79, 88, 94, 142, 151, 184, 190, 193, 280, 286, 1336.

Conventions:
* As in the entry's Mathematica program (and needed to reproduce its data), z and w are counted
  as an unordered pair: a(n) counts quadruples (x, y, z, w) of natural numbers with z ≤ w.
* "x - y is twice a square" is x = y + 2 m^2 for some natural number m (so x ≥ y).
* "a(n) = 1 only for n = 16^k*m" is stated as an equivalence (each listed value has a(n) = 1).
-/

namespace OMA.S_oeis_a300712

open Classical in
/-- A300712(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).filter fun t : ℕ × ℕ × ℕ × ℕ =>
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = n ∧ t.2.2.1 ≤ t.2.2.2 ∧
      (IsSquare (3 * t.1) ∨ IsSquare t.2.1) ∧ ∃ m : ℕ, t.1 = t.2.1 + 2 * m ^ 2).card

/-- Sun's conjecture. -/
theorem main :
    (∀ n : ℕ, 0 < a n) ∧
    ∀ n : ℕ, (a n = 1 ↔ ∃ k m : ℕ,
      m ∈ ({0, 1, 3, 7, 21, 24, 46, 79, 88, 94, 142, 151, 184, 190, 193, 280, 286, 1336} : Finset ℕ) ∧
        n = 16 ^ k * m) := by
  sorry

end OMA.S_oeis_a300712
