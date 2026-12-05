import Mathlib

/-!
# The first-power multinomial sum

In the question, for p = 1 the sum of all s-multinomial coefficients of
order n is exactly sⁿ. The finite set piAntidiag enumerates all s-tuples of
nonnegative integers whose sum is n, as in the question.

Source: https://mathoverflow.net/questions/147042
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_147042

theorem main : ∀ s n : ℕ,
    (∑ k ∈ (Finset.univ : Finset (Fin s)).piAntidiag n,
      Nat.multinomial (Finset.univ : Finset (Fin s)) k) = s ^ n := by sorry

end OMA.S_mo_147042