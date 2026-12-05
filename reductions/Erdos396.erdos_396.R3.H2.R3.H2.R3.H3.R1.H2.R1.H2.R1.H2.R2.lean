import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Block divisibility prime by prime (`R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2.R2`)

The step asks for arbitrarily large `k` and `n > k` with `(k + 1)! ∣ n + 1` such that every
block term `n - i`, `i ≤ k`, divides `C(2n, n)`.

`H1` is the prime-by-prime test for divisibility: for positive `a` and `b`, if
`v_p(a) ≤ v_p(b)` for every prime `p`, then `a ∣ b`.

`H2` is the step with each divisibility `n - i ∣ C(2n, n)` written as the valuation
inequalities `v_p(n - i) ≤ v_p(C(2n, n))` at every prime. Since `n - i > 0` and
`C(2n, n) > 0`, `H1` turns these back into the divisibilities, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2

open Finset

/-- Valuation inequalities at every prime give divisibility of positive integers. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (∀ p : ℕ, p.Prime → a.factorization p ≤ b.factorization p) → a ∣ b

/-- The step with the block divisibilities written prime by prime. -/
def H2 : Prop := ∀ K : ℕ, ∃ k ≥ K, ∃ n > k, (k+1).factorial ∣ n+1 ∧
  ∀ i ≤ k, ∀ p : ℕ, p.Prime → (n-i).factorization p ≤ n.centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hk, n, hn, hf, h⟩ := h2 K
  refine ⟨k, hk, n, hn, hf, fun i hi => ?_⟩
  exact h1 (n - i) n.centralBinom (by omega) (Nat.centralBinom_pos n) (h i hi)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R2
