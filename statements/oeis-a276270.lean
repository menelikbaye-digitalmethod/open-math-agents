import Mathlib

/-!
# OEIS A276270: number of solutions to x^3 + y^2 + 1 == 0 (mod n)

Source: https://oeis.org/A276270
Credit: Sudharsan Rajendiran

A276270(n) is the number of solutions to the congruence `x^3 + y^2 + 1 ≡ 0 (mod n)`.
Zhi-Wei Sun (Aug 2016) stated two conjectures in this entry:
1. If `{k, m}` is one of the pairs {3,2}, {7,2}, {11,5}, {11,7}, {13,2}, {13,11}, {17,2}, {17,5},
   {17,10}, {17,11}, {19,2}, {19,3}, {19,7}, {19,9}, {19,13}, {19,14}, {23,17}, {23,19}, {25,11},
   {29,5}, {29,7}, {29,13}, {29,23}, then `{x^k + y^m : x, y ∈ ℤ}` contains a complete system of
   residues modulo any positive integer `n`, and so does `{x^k - y^m : x, y ∈ ℤ}`.
2. If `P(x)` and `Q(y)` are non-constant polynomials with integer coefficients, there is a positive
   integer `N(P, Q)` such that for any prime `p > N(P, Q)` the set
   `{P(x) + Q(y) : x, y = 0, 1, ..., p-1}` contains a complete system of residues modulo `p`.
   Moreover, when `Q(y) = y^2`, one may take `N = 5` for `P(x) = x^4`, `N = 11` for `P(x) = x^5`
   and `N = 13` for `P(x) = x^6`.
We state all of these as a conjunction.

Conventions: containing a complete system of residues modulo `n` means every residue class in
`ZMod n` is hit. The pairs are listed as ordered pairs `(k, m)`; the order does not matter
(for the difference, swapping gives the negated set, and the negation of a complete residue system
is one). Non-constant means `natDegree ≥ 1`.
-/

namespace OMA.S_oeis_a276270

/-- The pairs `(k, m)` of conjecture 1. -/
def pairs : Finset (ℕ × ℕ) :=
  {(3, 2), (7, 2), (11, 5), (11, 7), (13, 2), (13, 11), (17, 2), (17, 5), (17, 10), (17, 11),
    (19, 2), (19, 3), (19, 7), (19, 9), (19, 13), (19, 14), (23, 17), (23, 19), (25, 11), (29, 5),
    (29, 7), (29, 13), (29, 23)}

/-- `{P(x) + Q(y) : x, y = 0..p-1}` contains a complete system of residues modulo `p`. -/
def CoversMod (P Q : Polynomial ℤ) (p : ℕ) : Prop :=
  ∀ r : ZMod p, ∃ x ∈ Finset.range p, ∃ y ∈ Finset.range p,
    ((P.eval (x : ℤ) + Q.eval (y : ℤ) : ℤ) : ZMod p) = r

theorem main :
    (∀ km ∈ pairs, ∀ n : ℕ, 0 < n → ∀ r : ZMod n,
        (∃ x y : ℤ, ((x ^ km.1 + y ^ km.2 : ℤ) : ZMod n) = r) ∧
          (∃ x y : ℤ, ((x ^ km.1 - y ^ km.2 : ℤ) : ZMod n) = r)) ∧
      (∀ P Q : Polynomial ℤ, 1 ≤ P.natDegree → 1 ≤ Q.natDegree →
        ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → N < p → CoversMod P Q p) ∧
      (∀ p : ℕ, p.Prime → 5 < p → CoversMod (Polynomial.X ^ 4) (Polynomial.X ^ 2) p) ∧
      (∀ p : ℕ, p.Prime → 11 < p → CoversMod (Polynomial.X ^ 5) (Polynomial.X ^ 2) p) ∧
      (∀ p : ℕ, p.Prime → 13 < p → CoversMod (Polynomial.X ^ 6) (Polynomial.X ^ 2) p) := by
  sorry

end OMA.S_oeis_a276270
