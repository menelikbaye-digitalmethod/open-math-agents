import Mathlib

/-!
# The Cartan–Drinfeld factorization of root monomials

David Hernandez, *Representations of shifted quantum affine algebras*, Equation (9.20).
https://arxiv.org/abs/2010.06996

The i-th Cartan row and its symmetrizer determine the rational root monomial
from Section 5.5. Its factorization uses the two spectral shifts of the
Cartan–Drinfeld monomial Λ from Section 9.2. Rational ℓ-weights are represented
coordinatewise by units of the complex rational function field.
-/

namespace OMA.S_arxiv_2010_06996

noncomputable def spectral (q a : ℂˣ) (e : ℤ) : (RatFunc ℂ)ˣ :=
  Units.mk0 (algebraMap (Polynomial ℂ) (RatFunc ℂ)
    (1 - Polynomial.C (↑(a * q ^ e) : ℂ) * Polynomial.X)) (by
    intro h
    have hz := (RatFunc.algebraMap_injective ℂ) (h.trans (map_zero _).symm)
    simpa using congrArg (Polynomial.eval (0 : ℂ)) hz)

noncomputable def rootConstant (q : ℂˣ) (b : ℤ) : (RatFunc ℂ)ˣ :=
  Units.map (RatFunc.C (K := ℂ)).toMonoidHom (q ^ b)

noncomputable def rootMonomial (q a : ℂˣ) (r c : ℤ) : (RatFunc ℂ)ˣ :=
  rootConstant q (r * c) * (spectral q a (-(r * c)) / spectral q a (r * c))

noncomputable def cartanDrinfeld (q a : ℂˣ) (r c e : ℤ) : (RatFunc ℂ)ˣ :=
  if c = 2 then spectral q a (e - r) * spectral q a (e + r)
  else if c = -1 then (spectral q a e)⁻¹
  else if c = -2 then (spectral q a (e - 1) * spectral q a (e + 1))⁻¹
  else if c = -3 then
    (spectral q a (e - 2) * spectral q a e * spectral q a (e + 2))⁻¹
  else 1

theorem main :
    ∀ (n : ℕ) (i : Fin n) (C : Fin n → ℤ) (r : ℤ) (q a : ℂˣ),
    C i = 2 → 0 < r →
    (∀ j, j ≠ i → C j = 0 ∨ C j = -1 ∨ C j = -2 ∨ C j = -3) →
    (∀ j, C j = -2 ∨ C j = -3 → r = 1) →
    (∀ m : ℕ, 0 < m → q ^ m ≠ 1) →
    (fun j => rootMonomial q a r (C j)) =
      (fun j => rootConstant q (r * C j) *
        (cartanDrinfeld q a r (C j) (-r) / cartanDrinfeld q a r (C j) r)) := by
  sorry

end OMA.S_arxiv_2010_06996
