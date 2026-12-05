import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1
import Mathlib

/-!
# Step `OeisA215926.conjecture_1.R1.H2.R1.H2`: local congruences
Put `A = 2^(a+1)`. If `1 + (A - 1) σ(m) = A m` then `p ∣ 1 + (A - 1) σ(m)` for every prime `p ∣ m`.
Writing `m = p^e m'` with `p ∤ m'`, `σ(m) = σ(p^e) σ(m')` and `σ(p^e) ≡ 1 (mod p)`, so
`p ∣ 1 + (A - 1) σ(m / p^(v_p m))`.
* `H1`: some prime `p ∣ m` violates this congruence;
* `H2`: every prime `p ∣ m` satisfies it (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ a m q : ℕ, 1 ≤ a → Odd m → IsSquare m → 3 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, 2 ^ (a + 1) < p) →
    q.Prime → q ∣ m → ¬ q ∣ 1 + (2 ^ (a + 1) - 1) * σ 1 (m / q ^ m.factorization q) →
    1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 ^ (a + 1) * m → False

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → IsSquare m → 3 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, 2 ^ (a + 1) < p) →
    (∀ q : ℕ, q.Prime → q ∣ m → q ∣ 1 + (2 ^ (a + 1) - 1) * σ 1 (m / q ^ m.factorization q)) →
    1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 ^ (a + 1) * m → False

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 a m c1 c2 c3 c4 c5
  by_cases h : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧
      ¬ q ∣ 1 + (2 ^ (a + 1) - 1) * σ 1 (m / q ^ m.factorization q)
  · obtain ⟨q, hq, hqm, hnd⟩ := h
    exact h1 a m q c1 c2 c3 c4 c5 hq hqm hnd
  · push_neg at h
    exact h2 a m c1 c2 c3 c4 c5 h

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1
