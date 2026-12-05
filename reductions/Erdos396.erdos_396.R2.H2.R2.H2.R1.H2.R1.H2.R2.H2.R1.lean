import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Dropping the last digit before dividing (`R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that every prime `p > B`
with a factor `n - i` (`i ≤ k`) gives a digit or carry condition on `n`.

`H1` is the last-digit identity: if `n % p = i` then `(n - i) / p = n / p`.

`H2` is the step with `(n - i) / p` written as `n / p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

/-- Removing the last digit `i = n % p` does not change the quotient by `p`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

/-- The step with the digits read off `n / p` directly. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        (p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
          p ^ (j + 1) ≤ 2 * (p * ((M * (t + 1) - 1) / p % p ^ j) + i))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, E, hE, hc, hg⟩ := h M hM hs
  refine ⟨T, E, hE, hc, fun t ht htE p hp hBp i hi hr => ?_⟩
  rcases hg t ht htE p hp hBp i hi hr with h0 | ⟨j, hj, hc'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj, by rw [h1 _ p i hr]; exact hc'⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
