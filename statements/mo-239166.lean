import Mathlib

/-!
# A coefficient of the Lambert-series rearrangement

The question identifies the coefficient of xⁿ in ∑ₖ k(xᵏ) with the sum
of a_d over divisors d of n. We verify the n = 6 case for arbitrary integer
coefficients, summing the finitely many possible factor pairs.

Source: https://mathoverflow.net/questions/239166
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239166

theorem main : ∀ a : ℕ → ℤ,
    (∑ d ∈ Finset.range 7, ∑ k ∈ Finset.range 7,
      if d*k=6 then a d else 0) = ∑ d ∈ Nat.divisors 6, a d := by sorry

end OMA.S_mo_239166