import Mathlib

/-!
# Archimedean discreteness of polynomial Galois group strata

Source: https://mathoverflow.net/questions/278445
Credit: @romechenko

Translation by a small nonzero rational number preserves the splitting
field and gives a Galois-equivariant translation of all roots. Thus every
nonconstant polynomial over an archimedean number field is approached by
distinct polynomials of the same degree and the same root-action type.
For integral coefficients, each two distinct polynomials are separated
by at least one in some coefficient.
-/

open Polynomial

namespace OMA.S_mo_278445

theorem main :
    (∀ {K : Type} [Field K] [CharZero K] (embedding : K →+* ℂ)
      (f : K[X]), 0 < f.natDegree → ∀ ε : ℝ, 0 < ε →
      ∃ a : ℚ, a ≠ 0 ∧
        let g := f.comp (X + C (a : K))
        g ≠ f ∧ g.natDegree = f.natDegree ∧ g.leadingCoeff = f.leadingCoeff ∧
          (∀ i : ℕ, ‖embedding (g.coeff i) - embedding (f.coeff i)‖ < ε) ∧
          ∃ e : f.SplittingField ≃ₐ[K] g.SplittingField,
            ∀ r : f.SplittingField,
              r ∈ f.rootSet f.SplittingField ↔
                e r - algebraMap K g.SplittingField (a : K) ∈
                  g.rootSet g.SplittingField) ∧
    (∀ f g : ℤ[X], f ≠ g → ∃ i : ℕ, 1 ≤ |f.coeff i - g.coeff i|) := by
  sorry

end OMA.S_mo_278445
