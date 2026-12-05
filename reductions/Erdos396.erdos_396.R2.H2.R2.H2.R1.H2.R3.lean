import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
import Mathlib

/-!
# Primes above `n` play no role (`Erdos396.R2.H2.R2.H2.R1.H2.R3`)

The step asks for few exceptional `t` such that, with `n = M (t + 1) - 1`, for each `i ≤ k` and
each prime `p > B` dividing `n - i`, either `p ≤ 2 i` or there is a carry at some position
`j ≥ 2`: `p ^ j ≤ 2 (n % p ^ j)`.

If `i < n` and `p ∣ n - i`, then `n - i` is a positive multiple of `p`, so `p ≤ n`. This is
`H1`. (Here `n ≥ M - 1 > k ≥ i`.) So no prime above `n` ever triggers the clause.

`H2` is the step with the prime clause restricted to the primes `B < p ≤ n`, a finite range for
each `t`: the open core with the vacuous part removed.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3

open Finset

/-- A prime dividing `n - i` with `i < n` is at most `n`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < n → p ∣ n - i → p ≤ n

/-- The exceptional-set bound with the prime clause restricted to `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hcarry t ht htE p hp hBp (h1 (M * (t + 1) - 1) p i (by omega) hdvd) i hi hdvd

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3
