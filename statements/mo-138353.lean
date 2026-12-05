import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Bound on number of multiplications required to generate a matrix algebra from generators?

Source: https://mathoverflow.net/questions/138353
Credit: @yhay81

The question considers `n` complex `D × D` matrices `M_1, ..., M_n` and the algebra they
generate, and asks how to find that subalgebra and how many multiplications are needed to
generate its elements. A comment answers: certainly `D^2` multiplications always suffice. With
`𝒜_N` the vector space spanned by all products of length up to `N`, if `𝒜_N = 𝒜_{N+1}` then
`𝒜_N = 𝒜_{N+m}` for all `m ≥ 1`, and since `𝒜_1 ⊆ 𝒜_2 ⊆ ⋯ ⊆ 𝒜_{D^2+1}` all have dimension at
most `D^2`, some `N ≤ D^2` has `dim 𝒜_N = dim 𝒜_{N+1}`.

That bound is stated here: every product `M_{i_1} ⋯ M_{i_k}` (`k ≥ 1`) of the generators lies in
`𝒜_{D^2}`, the complex span of the products of length between `1` and `D^2`. So the algebra
generated (without unit) by the `M_i` is `𝒜_{D^2}`.

Not stated here: algorithms for computing the generated subalgebra, and the questions on the
number of multiplications needed for matrix units when the generated algebra is not the full
matrix algebra.
-/

namespace OMA.S_mo_138353

/-- `𝒜_N`: the span of all products of at least one and at most `N` of the generators. -/
def span_upto {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  Submodule.span ℂ {P | ∃ l : List (Fin n), 1 ≤ l.length ∧ l.length ≤ N ∧ P = (l.map M).prod}

/-- Products of length at most `D^2` span all products of the generators. -/
theorem main :
    ∀ (D n : ℕ) (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (l : List (Fin n)), 1 ≤ l.length →
      (l.map M).prod ∈ span_upto M (D ^ 2) := by
  sorry

end OMA.S_mo_138353
