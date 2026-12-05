import Mathlib

/-!
# Given a chain of commuting matrices over the complex numbers, can we build one over the reals?

Source: https://mathoverflow.net/questions/364781 (Ralph Morrison, 3 July 2020).
Credit: @marcusbuffett

The question: suppose `A` and `B` are `n × n` matrices with real entries, and `X` and `Y` are
non-scalar `n × n` matrices with complex entries such that `A X = X A`, `X Y = Y X` and
`B Y = Y B`. Is it necessarily the case that there exist non-scalar matrices `X'` and `Y'` with
real entries such that `A X' = X' A`, `X' Y' = Y' X'` and `B Y' = Y' B`?

`main` states that implication for every size `n`.

Conventions used in this translation:
* matrices are `Matrix (Fin n) (Fin n) K`, and a real matrix is viewed as a complex one entrywise
  through `Matrix.map` with the coercion `ℝ → ℂ`;
* a matrix `M` is non-scalar when `M ≠ c • 1` for every scalar `c` of its field.
-/

namespace OMA.S_mo_364781

/-- A real or complex square matrix is non-scalar: it is not a scalar multiple of the identity. -/
def NonScalar {K : Type} [Semiring K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ c : K, M ≠ c • (1 : Matrix (Fin n) (Fin n) K)

/-- A complex commuting chain `A ~ X ~ Y ~ B` with non-scalar links forces a real one. -/
theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
      (∃ X Y : Matrix (Fin n) (Fin n) ℂ, NonScalar X ∧ NonScalar Y ∧
        A.map ((↑) : ℝ → ℂ) * X = X * A.map ((↑) : ℝ → ℂ) ∧ X * Y = Y * X ∧
        B.map ((↑) : ℝ → ℂ) * Y = Y * B.map ((↑) : ℝ → ℂ)) →
      ∃ X' Y' : Matrix (Fin n) (Fin n) ℝ, NonScalar X' ∧ NonScalar Y' ∧
        A * X' = X' * A ∧ X' * Y' = Y' * X' ∧ B * Y' = Y' * B := by
  sorry

end OMA.S_mo_364781
