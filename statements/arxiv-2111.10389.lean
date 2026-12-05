import Mathlib

/-!
# Matrices of determinant D with eigenvalue 1 over ℤ/p^k

Source: https://arxiv.org/abs/2111.10389, Proposition prop:1eig in Section 5, Computing the
distribution (Nathanaël Munier and Ari Shnidman, "Sandpile groups of supersingular isogeny graphs").

The proposition: fix k ≥ 1 and a unit D with v(1 - D) = 0. Then the number
N(k, D) = #{g ∈ GL_2(O/m^k) : det (g - 1) = 0 and det g = D} equals λ^(2k-1) (λ + 1), where λ is
the size of the residue field of O.

Conventions matched: O is taken to be ℤ_p, so O/m^k is `ZMod (p ^ k)` and λ = p. The condition
v(1 - D) = 0 says that 1 - D is a unit. A matrix with determinant the unit D is automatically
invertible, so counting all 2 × 2 matrices over `ZMod (p ^ k)` with `g.det = D` and
`(g - 1).det = 0` counts the same set as the paper's GL_2. The count is `Nat.card` of the subtype.

Credit: @yhay81

Not stated here: the proposition for a general complete discrete valuation ring O (only the
case O = ℤ_p), and the paper's results on sandpile groups of supersingular isogeny graphs.
-/

namespace OMA.S_arxiv_2111_10389

theorem main : ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), 1 ≤ k → ∀ D : ZMod (p ^ k), IsUnit D →
    IsUnit (1 - D) →
    Nat.card {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) // g.det = D ∧ (g - 1).det = 0} =
      p ^ (2 * k - 1) * (p + 1) := by
  sorry

end OMA.S_arxiv_2111_10389
