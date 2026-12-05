import Mathlib

/-!
# OEIS A224416: least prime modulo which the Catalan polynomial is irreducible

Source: https://oeis.org/A224416
Credit: Sudharsan Rajendiran

A224416(n) is the least prime `p` such that the polynomial `Σ_{k=0}^n C_k x^(n-k)` is irreducible
modulo `p`, where `C_k = binomial(2k,k)/(k+1)` is the k-th Catalan number. Zhi-Wei Sun conjectured
(April 2013):
(i) a(n) ≤ n^2 + n + 5 for each n > 0, and the Galois group of `Σ_{k=0}^n C_k x^(n-k)` over the
rationals is isomorphic to the symmetric group S_n;
(ii) for any positive integer n, the polynomial `Σ_{k=0}^n binomial(2k,k) x^(n-k)` is irreducible
modulo some prime if and only if n is not of the form 2k(k+1) with k a positive integer;
(iii) for any positive integer n, the polynomial `Σ_{k=0}^n T_k x^(n-k)` is irreducible modulo some prime
not exceeding n^2 + n + 5, where `T_k` is the central trinomial coefficient (A002426), the coefficient
of x^k in (x^2 + x + 1)^k.

We state the conjunction of all of these. The bound a(n) ≤ n^2 + n + 5 is stated equivalently as the
existence of a prime `p ≤ n^2 + n + 5` modulo which the polynomial is irreducible.

Conventions: integer polynomials are reduced modulo `p` via `Polynomial.map (Int.castRingHom (ZMod p))`
(all these polynomials are monic, so the degree n is kept). The Galois group is `Polynomial.Gal` of the
polynomial mapped to `ℚ`, and isomorphic to S_n means a group isomorphism with `Equiv.Perm (Fin n)`.
-/

namespace OMA.S_oeis_a224416

open Polynomial

/-- The Catalan polynomial `Σ_{k=0}^n C_k x^(n-k)` over `ℤ`. -/
noncomputable def catPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (catalan k : ℤ) * X ^ (n - k)

/-- The polynomial `Σ_{k=0}^n binomial(2k,k) x^(n-k)` over `ℤ`. -/
noncomputable def binomPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((Nat.choose (2 * k) k : ℕ) : ℤ) * X ^ (n - k)

/-- The central trinomial coefficient `T_k` (A002426): the coefficient of `x^k` in `(x^2 + x + 1)^k`. -/
noncomputable def centralTrinomial (k : ℕ) : ℤ :=
  ((X ^ 2 + X + 1 : ℤ[X]) ^ k).coeff k

/-- The polynomial `Σ_{k=0}^n T_k x^(n-k)` over `ℤ`. -/
noncomputable def trinomPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (centralTrinomial k) * X ^ (n - k)

/-- `f` is irreducible modulo `p`. -/
def IrredMod (f : ℤ[X]) (p : ℕ) : Prop :=
  Irreducible (f.map (Int.castRingHom (ZMod p)))

theorem main :
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (catPoly n) p) ∧
    (∀ n : ℕ, 0 < n →
      Nonempty (((catPoly n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n))) ∧
    (∀ n : ℕ, 0 < n →
      ((∃ p : ℕ, p.Prime ∧ IrredMod (binomPoly n) p) ↔ ¬ ∃ k : ℕ, 0 < k ∧ n = 2 * k * (k + 1))) ∧
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (trinomPoly n) p) := by
  sorry

end OMA.S_oeis_a224416
