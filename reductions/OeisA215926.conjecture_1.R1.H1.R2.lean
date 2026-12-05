import OMAReductions.R_OeisA215926_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA215926.conjecture_1.R1.H1`: local congruences for odd almost perfect numbers
If `1 + σ(k) = 2k` then `p ∣ 1 + σ(k)` for every prime `p ∣ k`. Writing `k = p^e m` with `p ∤ m`,
`σ(k) = σ(p^e) σ(m)` and `σ(p^e) ≡ 1 (mod p)`, so `p ∣ 1 + σ(k / p^(v_p k))`.
* `H1`: some prime `p ∣ k` violates this congruence;
* `H2`: every prime `p ∣ k` satisfies it (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R2

open OeisA215926 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ k p : ℕ, Odd k → 1 + σ 1 k = 2 * k → p.Prime → p ∣ k →
    ¬ p ∣ 1 + σ 1 (k / p ^ k.factorization p) → k = 1

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1 + σ 1 k = 2 * k →
    (∀ p : ℕ, p.Prime → p ∣ k → p ∣ 1 + σ 1 (k / p ^ k.factorization p)) → k = 1

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1.H1 := by
  intro h1 h2 k hk he
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ¬ p ∣ 1 + σ 1 (k / p ^ k.factorization p)
  · obtain ⟨p, hp, hpk, hnd⟩ := h
    exact h1 k p hk he hp hpk hnd
  · push_neg at h
    exact h2 k hk he h

end OMA.R_OeisA215926_conjecture_1_R1_H1_R2
