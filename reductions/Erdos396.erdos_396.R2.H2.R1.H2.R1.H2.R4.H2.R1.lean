import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Block divisors by residue (`R2.H2.R1.H2.R1.H2.R4.H2.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that every prime `p > B` dividing a block term `n - i` (`i ≤ k`) satisfies `p ≤ 2 i` or a base-`p` digit condition on `n`.

`H1` identifies a prime divisor of a block term by its residue: if `i < p`, `i ≤ n` and
`p ∣ n - i`, then `n % p = i`.

`H2` is the step with the divisibility `p ∣ n - i` replaced by the residue condition `n % p = i`. Here `i ≤ k < B < p` and `n ≥ M - 1 > k ≥ i`, so by `H1` `H2` gives the step. (The two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R1

open Finset

/-- A prime divisor `p` of `n - i` with `i < p` and `i ≤ n` leaves residue `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        (p ≤ 2 * i ∨ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hg t ht p hp hBp i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R1
