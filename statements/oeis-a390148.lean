import Mathlib

/-!
# A390148: split primes divide one or two other radii

Source: https://oeis.org/A390148
Credit: @marcusbuffett

A390148 lists the ordered quadruples of coprime positive integers `{r1..r4}` for which spheres
of radius `r1..r4` are tangent to a plane when arranged as mutually tangent to one another. For
four mutually tangent spheres together with a tangent plane (curvature `0`), the
Soddy-Gosset relation reads `(Σ 1/r_i)^2 = 3 Σ (1/r_i)^2`.

Conjecture ("observed for rows n -> 1000 and conjectured for n -> oo"): for each term in a
quadruple that is divisible by a positive power of a prime `p ≡ 1 (mod 3)`, 1 or 2 of the other
terms are divisible by at least the same positive power of `p`.

The property is invariant under reordering the quadruple, so it is stated here for every
coprime positive solution `r : Fin 4 → ℕ`, without the ordering.
-/

namespace OMA.S_oeis_a390148

open Finset

/-- The gcd of the four radii. -/
def gcd4 (r : Fin 4 → ℕ) : ℕ := univ.gcd r

/-- The relation for four mutually tangent spheres tangent to a common plane. -/
def sphereDescartes (r : Fin 4 → ℕ) : Prop :=
  (∑ i, (1 / r i : ℚ)) ^ 2 = 3 * ∑ i, (1 / r i : ℚ) ^ 2

theorem main :
    ∀ (r : Fin 4 → ℕ), (∀ i, 0 < r i) → gcd4 r = 1 → sphereDescartes r →
      ∀ (p : ℕ), p.Prime → p % 3 = 1 → ∀ (k : ℕ), 0 < k → ∀ (i : Fin 4), p ^ k ∣ r i →
        (univ.filter fun j => j ≠ i ∧ p ^ k ∣ r j).card = 1 ∨
        (univ.filter fun j => j ≠ i ∧ p ^ k ∣ r j).card = 2 := by
  sorry

end OMA.S_oeis_a390148
