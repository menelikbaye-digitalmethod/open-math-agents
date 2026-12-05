import Mathlib

/-!
# Numerical stability of root identification via Stieltjes residue sums

Source: https://mathoverflow.net/questions/226852
Credit: @zarnab222-dev

The source quotes, and uses, the following statement: for polynomials with simple roots, if
P(x) = (x-x_1)(x-x_2)...(x-x_n), then at any root x_k of P we have
P''(x_k) = 2 P'(x_k) sum_(j != k) 1/(x_k - x_j).
This states that identity for every n, all pairwise distinct complex numbers x_1, ..., x_n and every k.
Conventions: the roots are an injective map x : Fin n -> C, P is the product of the X - x_j in C[X],
P' and P'' are formal derivatives (Polynomial.derivative) evaluated at x_k.
-/

namespace OMA.S_mo_226852

open Polynomial

theorem main : ∀ (n : ℕ) (x : Fin n → ℂ), Function.Injective x → ∀ k : Fin n,
    (derivative (derivative (∏ j, (X - C (x j))))).eval (x k) =
      2 * (derivative (∏ j, (X - C (x j)))).eval (x k) *
        ∑ j ∈ Finset.univ.erase k, 1 / (x k - x j) := by
  sorry

end OMA.S_mo_226852
