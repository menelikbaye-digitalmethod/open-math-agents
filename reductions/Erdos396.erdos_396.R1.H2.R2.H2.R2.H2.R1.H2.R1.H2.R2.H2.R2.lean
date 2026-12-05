import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Weighted central binomial divisibility prime by prime (`R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1`)

The step asks, for every `r`, for `a` and `d > 0` such that each of the `r d` integers
`x = a + j + 1`, `j < r d`, divides `d * C(2x, x)`.

`H1` is the prime-by-prime test for divisibility: for positive `a` and `b`, if
`v_p(a) ≤ v_p(b)` for every prime `p`, then `a ∣ b`.

`H2` is the step with each divisibility written as the valuation inequalities
`v_p(x) ≤ v_p(d * C(2x, x))` at every prime. Since `x > 0` and `d * C(2x, x) > 0`, `H1` turns
these back into the divisibilities, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2

/-- Valuation inequalities at every prime give divisibility of positive integers. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (∀ p : ℕ, p.Prime → a.factorization p ≤ b.factorization p) → a ∣ b

/-- The step with the divisibilities written prime by prime. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → ∀ p : ℕ, p.Prime →
      (a + j + 1).factorization p ≤ (d * (a + j + 1).centralBinom).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 r
  obtain ⟨a, d, hd, h⟩ := h2 r
  refine ⟨a, d, hd, fun j hj => ?_⟩
  exact h1 (a + j + 1) (d * (a + j + 1).centralBinom) (by omega)
    (Nat.mul_pos hd (Nat.centralBinom_pos _)) (h j hj)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2
