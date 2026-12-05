import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# Endpoint carries from digits (`R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R1.H1.R1`)

The step asks for a positive-density set `S` of `u` such that, with
`n = B! ^ (k + 1) (u + 1) - 1`, every prime `p > B` dividing a block term `n - i` (`i ≤ k`)
satisfies a base-`p` condition. Here the condition is a carry of `n + n`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step asking for an upper-half digit of `n` instead of a carry. By `H1` (with `j = r + 1`) the set `S` given by `H2` serves for the step. (A carry always comes from some upper-half digit, so the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1

open Finset
open scoped Classical

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 K
  obtain ⟨k, hk, C, hC, h⟩ := h2 K
  refine ⟨k, hk, C, hC, fun B₀ => ?_⟩
  obtain ⟨B, hB, h'⟩ := h B₀
  refine ⟨B, hB, fun T₀ => ?_⟩
  obtain ⟨T, hT, S, hS, hcard, hu⟩ := h' T₀
  refine ⟨T, hT, S, hS, hcard, fun u hu' => ?_⟩
  intro n p hp hBp i hi hd
  obtain ⟨r, hr⟩ := hu u hu' p hp hBp i hi hd
  exact ⟨r + 1, by omega, h1 p _ r hr⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1
