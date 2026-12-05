import Mathlib

/-!
# Cancellation of four lacunary frequencies

Samuel Ekstroem, Matteo Tanzi, and Giuseppe Tenaglia, *Uniformly Expanding
Coupled Maps: Self-Consistent Transfer Operators and Propagation of Chaos*,
Appendix B, frequency cancellation in the fourth-moment computation for Hℓ.
https://arxiv.org/abs/2209.13571

For q at least five, a zero signed sum of four powers of q must pair equal
frequencies with opposite signs. The two displayed forms cover the mixed
sign patterns up to reordering and overall sign. This is the cancellation
used to isolate the surviving terms in the fourth moment.
-/

namespace OMA.S_arxiv_2209_13571

theorem main : ∀ (q : ℕ), 5 ≤ q → ∀ (a b c d : ℕ),
    (q ^ a + q ^ b = q ^ c + q ^ d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    q ^ a ≠ q ^ b + q ^ c + q ^ d := by
  sorry

end OMA.S_arxiv_2209_13571
