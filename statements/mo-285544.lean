import Mathlib

/-!
# Solutions of the matrix equation `M_ij (M⁻¹)_ji = N_ij (N⁻¹)_ji`

Source: https://mathoverflow.net/questions/285544
Credit: @marcusbuffett

Question (MathOverflow 285544, 2017). For invertible `n × n` matrices `M` and `N`, consider
the equation `M i j * (M⁻¹) j i = N i j * (N⁻¹) j i` for all `i, j`. Given `M`, the obvious
solutions are `N i j = λ i * μ j * M i j` and `N i j = λ i * μ j * (M⁻¹) j i` for arbitrary
vectors `λ` and `μ`. The asker asks what all the solutions are, and in particular whether the
obvious ones are all of them.

`main` states the negative answer to that question: it is not true that, for every `n` and all
invertible real matrices `M` and `N` satisfying the equation, `N` is one of the two obvious
solutions.

Conventions:
* Matrices are `Matrix (Fin n) (Fin n) ℝ`; invertibility is `IsUnit M.det`, and `M⁻¹` is
  Mathlib's matrix inverse.
-/

namespace OMA.S_mo_285544

/-- Not every solution of `M i j * M⁻¹ j i = N i j * N⁻¹ j i` is of the form
`N i j = λ i μ j M i j` or `N i j = λ i μ j M⁻¹ j i`. -/
theorem main :
    ¬ ∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℝ), IsUnit M.det → IsUnit N.det →
      (∀ i j, M i j * M⁻¹ j i = N i j * N⁻¹ j i) →
      ∃ l m : Fin n → ℝ,
        (∀ i j, N i j = l i * m j * M i j) ∨ (∀ i j, N i j = l i * m j * M⁻¹ j i) := by
  sorry

end OMA.S_mo_285544
