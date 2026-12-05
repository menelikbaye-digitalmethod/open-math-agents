import Mathlib

/-!
# Subalgebras defined by coefficient equalities

Source: https://mathoverflow.net/questions/365235
Credit: @harryxo

The question asks for examples of weights and pairs of monomials for which
the weighted coefficient equalities define a subalgebra.

## Formalization notes

Here is a family of examples. The weights are multiplicative under monomial
multiplication and the pairs are all (a, e a) for a family of additive
equivalences e of the exponent monoid. For example, variables can be rescaled
before taking invariants under permutations. Unit weights and all variable
permutations give the symmetric polynomial example from the question.

A monomial is a finitely supported exponent vector. The variable type is
arbitrary, so the result covers finite and infinite variable sets. Both
polynomials and formal power series are included. A disproof would refute
the indicated family of examples.
-/

namespace OMA.S_mo_365235

theorem main : ∀ (k : Type*) [Field k] (ι : Type*)
    (c : Multiplicative (ι →₀ ℕ) →* k)
    (E : Set ((ι →₀ ℕ) ≃+ (ι →₀ ℕ))),
    (∃ A : Subalgebra k (MvPolynomial ι k), ∀ f : MvPolynomial ι k,
      f ∈ A ↔ ∀ e ∈ E, ∀ a : ι →₀ ℕ,
        c (Multiplicative.ofAdd a) * MvPolynomial.coeff a f =
          c (Multiplicative.ofAdd (e a)) * MvPolynomial.coeff (e a) f) ∧
    (∃ A : Subalgebra k (MvPowerSeries ι k), ∀ f : MvPowerSeries ι k,
      f ∈ A ↔ ∀ e ∈ E, ∀ a : ι →₀ ℕ,
        c (Multiplicative.ofAdd a) * MvPowerSeries.coeff a f =
          c (Multiplicative.ofAdd (e a)) * MvPowerSeries.coeff (e a) f) := by
  sorry

end OMA.S_mo_365235
