import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1
import Mathlib

/-!
# Endpoint carries from digits (`R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1.H1.R1`)

The step asks for many `u < U` such that, with `n = B! ^ (k + 1) (u + 1) - 1`, every prime `p > B` dividing a block term `n - i` (`i ≤ k`) gives a carry of `n + n`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step asking for an upper-half digit of `n` instead of a carry. By `H1` (with `j = r + 1`) every `u` counted by `H2` is counted by the step. (A carry always comes from some upper-half digit, so the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1

open Finset
open scoped Classical BigOperators

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B U : ℕ, k + 2 ≤ B ∧ 0 < U ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (U / B + Nat.sqrt (M * U)) <
    ((range U).filter fun u =>
      let n := M * (u + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ n - i →
        ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 k
  obtain ⟨B, U, hB, hU, h⟩ := h2 k
  refine ⟨B, U, hB, hU, lt_of_lt_of_le h (card_le_card ?_)⟩
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  refine ⟨hu.1, fun i hi p hp hBp hd => ?_⟩
  obtain ⟨r, hr⟩ := hu.2 i hi p hp hBp hd
  exact ⟨r + 1, by omega, h1 p _ r hr⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1
