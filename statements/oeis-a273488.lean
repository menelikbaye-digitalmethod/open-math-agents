import Mathlib

/-!
# A273488: Number of triples (x,y,z) with x,y,z in {0,...,n-1} such that x + y + z is
a cube and x^3 + 5*y^3 + 24*z^3 == 2 (mod n).

Source: https://oeis.org/A273488
Credit: @Mingjaam

The source conjectures (Sun): for any positive integer n, the set
{x^3 + 5*y^3 + 24*z^3 : x, y, z = 0, ..., n-1 and x + y + z is a cube} contains a
complete system of residues modulo n.

Reading used here: "x + y + z is a cube" means that x + y + z is a perfect cube of a
nonnegative integer, and "contains a complete system of residues modulo n" means
that for every r with 0 <= r < n, some element of the set is congruent to r modulo n.
-/

namespace OMA.S_oeis_a273488

theorem main : ∀ n : ℕ, 0 < n →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r := by
  sorry

end OMA.S_oeis_a273488
