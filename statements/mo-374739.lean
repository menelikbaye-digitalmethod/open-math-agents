import Mathlib

/-!
# Galois groups of the pencils det(A - x Aᵀ)

Source: https://mathoverflow.net/questions/374739
Credit: Sudharsan Rajendiran

For `A ∈ M_n(ℚ)` let `p_A(x) = det(A - x Aᵀ)`, a self-reciprocal polynomial. The question asks
whether, for every `p`, there is a matrix `A ∈ M_{2p}(ℚ)` such that the Galois group of `p_A`
is the wreath product `C₂ ≀ S_p`, the maximal Galois group of a self-reciprocal polynomial of
degree `2p` (of order `2^p p!`). The asker states being sure that the answer is yes; we state
that direction.

Formalization conventions: `p_A` is the determinant of the matrix `A - X • Aᵀ` over `ℚ[X]`, and
`Gal(p_A)` is Mathlib's `Polynomial.Gal` (the automorphism group of its splitting field over
`ℚ`). Since the Galois group of any self-reciprocal rational polynomial of degree at most `2p`
embeds into `C₂ ≀ S_p` (it permutes the root pairs `{r, 1/r}`), equality with `C₂ ≀ S_p` is
expressed as the group having cardinality `2^p * p!`. We take `p ≥ 1`.
-/

namespace OMA.S_mo_374739

open Polynomial

/-- The pencil polynomial `p_A(x) = det(A - x Aᵀ)` of a square rational matrix `A`. -/
noncomputable def pencilPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℚ[X] :=
  (A.map (fun a => C a) - (X : ℚ[X]) • A.transpose.map (fun a => C a)).det

theorem main :
    ∀ p : ℕ, 1 ≤ p → ∃ A : Matrix (Fin (2 * p)) (Fin (2 * p)) ℚ,
      Nat.card (pencilPoly A).Gal = 2 ^ p * Nat.factorial p := by
  sorry

end OMA.S_mo_374739
