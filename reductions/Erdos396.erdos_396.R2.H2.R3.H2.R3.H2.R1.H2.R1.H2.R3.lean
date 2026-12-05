import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# The divisibility hypothesis read as a last-digit condition (`R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R3`)

The step asks, with `n = M (t + 1) - 1`, that every prime `p > B` dividing a factor `n - i` (`i ≤ k`) has a base-`p` carry `p ^ j ≤ 2 (n % p ^ j)` (`j ≥ 1`).

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1` (here i ≤ k < 2 k + 2 ≤ B < p, and `n ≥ M - 1 > k ≥ i`).

`H2` is the step with that hypothesis `p ∣ n - i` replaced by `n % p = i`: the condition is
indexed by the residue of `n` modulo `p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3

open Finset

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The core with the divisibility hypothesis stated as a residue condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hg t ht p hp hBp i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3
