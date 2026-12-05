import OMAReductions.R_OeisA17666_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step `OeisA17666.conjecture.R1.H1.R1.H2.R1.H2`: local congruences for odd perfect numbers
If `σ(b) = 2b` then `p ∣ σ(b)` for every prime `p ∣ b`. Writing `b = p^e m` with `p ∤ m`,
`σ(b) = σ(p^e) σ(m)` and `σ(p^e) ≡ 1 (mod p)`, so `p ∣ σ(b / p^(v_p b))`.
* `H1`: some prime `p ∣ b` violates this congruence;
* `H2`: every prime `p ∣ b` satisfies it (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ b p : ℕ, 1 < b → Odd b → 4 ≤ b.primeFactors.card →
    p.Prime → p ∣ b → ¬ p ∣ σ 1 (b / p ^ b.factorization p) → σ 1 b ≠ 2 * b

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → Odd b → 4 ≤ b.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) → σ 1 b ≠ 2 * b

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b c1 c2 c3
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ σ 1 (b / p ^ b.factorization p)
  · obtain ⟨p, hp, hpb, hnd⟩ := h
    exact h1 b p c1 c2 c3 hp hpb hnd
  · push_neg at h
    exact h2 b c1 c2 c3 h

end OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R2
