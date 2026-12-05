import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3
import Mathlib

/-!
# Locating the prime in a factor (`Erdos396.R2.H2.R2.H2.R3.H3.R1`)

The step is an implication: from two carry-counting facts it concludes the exceptional-set
bound, in which, with `n = M (t + 1) - 1`, every prime `p > B` dividing the falling factorial
`n (n - 1) ⋯ (n - k)` has a carry `p ^ j ≤ 2 (n % p ^ j)` for some `j ≥ 1`.

`H1` locates the prime: a prime dividing the falling factorial `n.descFactorial (k + 1)` divides
one of its factors `n - i` with `i ≤ k`.

`H2` is the bound stated factor by factor: for each `i ≤ k` and each prime `p > B` dividing
`n - i` there is a carry. It gives the step without using the two premises.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1

open Finset

/-- A prime dividing a falling factorial divides one of its factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i

/-- The exceptional-set bound, factor by factor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3.H3 := by
  intro h1 h2 _ _ k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp hdvd => ?_⟩
  obtain ⟨i, hi, hpi⟩ := h1 (M * (t + 1) - 1) k p hp hdvd
  exact hcarry t ht htE p hp hBp i hi hpi

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1
