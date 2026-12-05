import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2
import Mathlib

/-!
# Locating the shifted factor and its last digit (`Erdos396.R2.H2.R2.H2.R1`)

The step asks for few exceptional `t` such that, with `n = M (t + 1) - 1`, every prime `p > B`
dividing the falling factorial `n (n - 1) ⋯ (n - k)` has a carry: `p ^ j ≤ 2 (n % p ^ j)` for
some `j ≥ 1`.

`H1` locates the prime: a prime dividing the falling factorial `n.descFactorial (k + 1)` divides
one of its factors `n - i` with `i ≤ k`. For `i < p` this forces `n % p = i`, so the carry
condition at `j = 1` reads `p ≤ 2 i`, a condition on the shift alone.

`H2` is the step in that form, factor by factor: for each `i ≤ k` and each prime `p > B` dividing
`n - i`, either `p ≤ 2 i` or there is a carry at some position `j ≥ 2`. For `B ≥ 2 k` the first
alternative never occurs, and the core only concerns carries beyond the last digit.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1

open Finset

/-- A prime dividing a falling factorial divides one of its factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i

/-- The exceptional-set bound, factor by factor, with the last digit separated. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp hdvd => ?_⟩
  obtain ⟨i, hi, hpi⟩ := h1 (M * (t + 1) - 1) k p hp hdvd
  rcases hcarry t ht htE p hp hBp i hi hpi with h0 | ⟨j, hj, hc⟩
  · refine ⟨1, le_refl 1, ?_⟩
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    obtain ⟨c, hc⟩ := hpi
    have hn : M * (t + 1) - 1 = i + p * c := by omega
    have hmod : (M * (t + 1) - 1) % p = i := by
      rw [hn, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [pow_one, hmod]
    exact h0
  · exact ⟨j, by omega, hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
