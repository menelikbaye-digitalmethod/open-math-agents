import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Dropping the last digit before dividing (`R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R2`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that every prime `p > B`
with a factor `n - i` (`i ≤ k`) gives a digit or carry condition on `n`.

`H1` is the last-digit identity: if `n % p = i` then `(n - i) / p = n / p`.

`H2` is the step with `(n - i) / p` written as `n / p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2

open Finset

/-- Removing the last digit `i = n % p` does not change the quotient by `p`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

/-- The step with the digits read off `n / p` directly. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hr => ?_⟩
  rcases hg t ht p hp hBp i hi hr with h0 | ⟨r, hr'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨r, by rw [h1 _ p i hr]; exact hr'⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2
