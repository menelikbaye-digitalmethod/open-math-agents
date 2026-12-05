import Mathlib

/-!
# OEIS A272203: p-defects of y^2 = x^3 - 1

Source: https://oeis.org/A272203
Credit: Sudharsan Rajendiran

A272203(n) = p - N(p), where p = prime(n) and N(p) = A272202(n) is the number of solutions (x, y)
of y^2 ≡ x^3 - 1 (mod p). For p ≡ 1 (mod 3), p = A^2 + 3 B^2 with A = A001479(m+1),
B = A001480(m+1) (positive integers), the entry conjectures that (4p - a(n)^2)/12 is the square
B^2, so that a(n) = + or - 2A.

Conventions: we index by the prime p itself rather than by n; solutions are counted as residues 0 ≤ x, y < p. A and B are the positive integers
with p = A^2 + 3 B^2 (unique for p ≡ 1 (mod 3)). The claim (4p - d^2)/12 = B^2 is stated as
4p - d^2 = 12 B^2 over ℤ.
-/

namespace OMA.S_oeis_a272203

/-- N(p): the number of pairs (x, y) with 0 ≤ x, y < p and y^2 ≡ x^3 - 1 (mod p). -/
def N (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter
    (fun xy : ℕ × ℕ => ((xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 - 1)) % (p : ℤ) = 0)).card

/-- The p-defect p - N(p). -/
def d (p : ℕ) : ℤ := (p : ℤ) - (N p : ℤ)

theorem main : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ A B : ℕ, 0 < A → 0 < B →
    p = A ^ 2 + 3 * B ^ 2 → 4 * (p : ℤ) - d p ^ 2 = 12 * (B : ℤ) ^ 2 := by
  sorry

end OMA.S_oeis_a272203
