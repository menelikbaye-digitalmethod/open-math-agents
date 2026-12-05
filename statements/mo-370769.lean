import Mathlib

/-!
# Complemented subspaces of `(⊕ ℓ_qⁿ)_p`

Source: https://mathoverflow.net/questions/370769

Question: Bourgain, Casazza, Lindenstrauss and Tzafriri proved that `ℓ₁` is the only nontrivial
complemented subspace of `(⊕ ℓ₂ⁿ)₁`, while `(⊕ ℓ₂ⁿ)_p` is just `ℓ_p` for `1 < p < ∞`. In the
general case `p ≠ q ≠ 2`, is `ℓ_p` the only nontrivial complemented subspace of `(⊕ ℓ_qⁿ)_p`? That
is, is every infinite-dimensional complemented subspace of `(⊕ ℓ_qⁿ)_p` isomorphic either to `ℓ_p`
or to the whole space? `main` states the positive answer for `1 < p < ∞` and `1 < q < ∞` with
`q ≠ 2` and `q ≠ p`.

Conventions:
* `ℓ_qⁿ` is `Fin n → ℝ` with the `q`-norm (`PiLp q`), and `(⊕ ℓ_qⁿ)_p` is the space `lp` of
  sequences `(xₙ)ₙ` with `xₙ ∈ ℓ_qⁿ`, normed by the `p`-norm of `(‖xₙ‖)ₙ`. The block `ℓ_q⁰` is the
  zero space and changes nothing.
* A complemented subspace is the range of a bounded linear projection `P` (`P ∘ P = P`). It is
  nontrivial when it is infinite-dimensional (every finite-dimensional subspace is complemented)
  and not isomorphic to the whole space. Isomorphisms are linear homeomorphisms (`≃L[ℝ]`), and
  the scalars are real.
* Exponents: for `p = 1` and `1 < q < ∞`, `q ≠ 2`, the answer is negative: `(⊕ ℓ_qⁿ)₁` has a
  complemented subspace isomorphic to `(⊕ ℓ₂ⁿ)₁` (a complemented form of Dvoretzky's theorem), as
  pointed out in the comments, which also say that the question is still open for `p ≠ 1`.
  `main` covers the range `1 < p < ∞`, `1 < q < ∞` discussed there; the endpoint exponents
  `p = ∞` (or `c₀`-sums) and `q ∈ {1, ∞}` are not covered. For `q = p` the space is `ℓ_p`, whose
  infinite-dimensional complemented subspaces are all isomorphic to `ℓ_p` (Pełczyński); that case
  is excluded, as in the question.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_370769

open scoped ENNReal

/-- The Banach space `(⊕ ℓ_qⁿ)_p`: sequences `(xₙ)ₙ` with `xₙ ∈ ℓ_qⁿ = PiLp q (Fin n → ℝ)`, normed
by the `p`-norm of `(‖xₙ‖)ₙ`. -/
abbrev SumSpace (p q : ℝ≥0∞) [Fact (1 ≤ q)] : Type :=
  lp (fun n : ℕ => PiLp q (fun _ : Fin n => ℝ)) p

theorem main :
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], 1 < p → p < ⊤ → 1 < q → q < ⊤ → q ≠ 2 →
      q ≠ p → ∀ P : SumSpace p q →L[ℝ] SumSpace p q, P.comp P = P →
        ¬ FiniteDimensional ℝ (LinearMap.range P.toLinearMap) →
          Nonempty (LinearMap.range P.toLinearMap ≃L[ℝ] lp (fun _ : ℕ => ℝ) p) ∨
            Nonempty (LinearMap.range P.toLinearMap ≃L[ℝ] SumSpace p q) := by
  sorry

end OMA.S_mo_370769
