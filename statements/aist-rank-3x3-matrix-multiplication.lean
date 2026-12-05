import Mathlib

/-!
# Tensor rank of 3×3 matrix multiplication: is it at most 22 over ℂ?

Source: https://doi.org/10.1038/s41586-022-05172-4 (AlphaTensor, Nature 2022); question
collected by Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: determine the tensor rank `R(⟨3,3,3⟩)` over `ℂ`
of the 3×3 matrix multiplication tensor, the least number `r` of products (linear form in
the entries of `A`) · (linear form in the entries of `B`) such that every entry of `A * B`
is a linear combination of them, for 3×3 matrices `A`, `B` (all coefficients complex).
Known: `19 ≤ R(⟨3,3,3⟩) ≤ 23` (Bläser, 2003; Laderman, 1976). Over `𝔽₂` the rank is
exactly 23 (Tomar, arXiv:2610.11823, Oct 2026), so no bilinear algorithm with integer
coefficients uses 22 multiplications; AlphaTensor found no 22-term decomposition either.
The concrete question the catalogue asks: is `R(⟨3,3,3⟩) ≤ 22` over `ℂ` (or over `ℚ` or
`ℝ`)?

Conventions of this translation.
* `main` is the `ℂ` form of the question: the field named in the catalogue's definition of
  `R(⟨3,3,3⟩)` and first in its question. The three fields are not interchangeable here:
  a decomposition with rational or real coefficients is also one over `ℂ`, but not
  conversely. So `main` is the weakest of the three readings: a 22-term decomposition over
  `ℚ` or `ℝ` would prove it, and a refutation must exclude complex decompositions too.
* A bilinear algorithm with `R` multiplications is given by three coefficient families
  `α β γ : Fin R → Fin 3 → Fin 3 → ℂ`: the `r`-th multiplication is the product of the
  linear form `∑ i j, α r i j * A i j` in the entries of `A` and the linear form
  `∑ i j, β r i j * B i j` in the entries of `B`, and the output entry `(i, k)` is the
  linear combination `∑ r, γ r i k * (r-th product)`. The algorithm is correct when this
  computes `A * B` for all complex `A B`. This is the standard equivalence between bilinear
  algorithms and rank decompositions of the matrix multiplication tensor:
  `HasRankDecomposition R` holds exactly when `R(⟨3,3,3⟩) ≤ R` over `ℂ`. The definition
  follows the merged statement `aist-rank-4x4-matrix-multiplication-char0`, with 3 in place
  of 4 and `ℂ` in place of `ℚ`.
* With Laderman's 23-term algorithm, `main` failing is exactly `R(⟨3,3,3⟩) = 23` over `ℂ`.
-/

namespace OMA.S_aist_rank_3x3_matrix_multiplication

/-- A bilinear algorithm with `R` multiplications for 3×3 matrix multiplication over `ℂ`:
coefficient families `α β γ` such that for all `A B` and all `i k`, the `γ`-combination of
the `R` products of `α`- and `β`-linear forms equals `(A * B) i k`. Equivalently, a
rank-`R` decomposition of the `⟨3,3,3⟩` tensor over `ℂ`. -/
def HasRankDecomposition (R : ℕ) : Prop :=
  ∃ α β γ : Fin R → Fin 3 → Fin 3 → ℂ,
    ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, ∀ i k : Fin 3,
      (A * B) i k = ∑ r : Fin R, γ r i k *
        (∑ p : Fin 3 × Fin 3, α r p.1 p.2 * A p.1 p.2) *
        (∑ p : Fin 3 × Fin 3, β r p.1 p.2 * B p.1 p.2)

/-- The question of the catalogue: is the tensor rank of `⟨3,3,3⟩` over `ℂ` at most 22,
i.e. can two 3×3 complex matrices be multiplied with 22 multiplications? -/
theorem main : HasRankDecomposition 22 := by
  sorry

end OMA.S_aist_rank_3x3_matrix_multiplication
