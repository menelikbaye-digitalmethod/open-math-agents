import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1
import Mathlib

/-!
# The divisibility condition as a carry (`R3.H2.R3.H2.R3.H3.R1.H2.R3.H2.R1.H1.R1`)

The step asks for a positive-density set `S` of `u` such that, with
`n = B! ^ (k + 1) (u + 1) - 1`, every prime `p > B` dividing a block term `n - i` (`i ≤ k`)
satisfies a base-`p` condition. Here the condition is `p ∣ C(2n, n)`.

`H1` is the carry direction of Kummer theorem: if `v + v` has a carry at base-`p` place
`j ≥ 1`, that is `p ^ j ≤ 2 (v % p ^ j)`, then `p` divides `v.centralBinom`.

`H2` is the step with `p ∣ C(2n, n)` written as a carry of `n + n` at some place `j ≥ 1`. By `H1` the set `S` given by `H2` serves for the step. (By Kummer theorem the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1

open Finset
open scoped Classical

/-- A carry in `v + v` at a base-`p` place `j ≥ 1` makes `p` divide `v.centralBinom`. -/
def H1 : Prop :=
  ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, hC, h⟩ := h2 k hk
  refine ⟨C, hC, fun B₀ => ?_⟩
  obtain ⟨B, hB, h'⟩ := h B₀
  refine ⟨B, hB, fun T₀ => ?_⟩
  obtain ⟨T, hT, S, hS, hcard, hu⟩ := h' T₀
  refine ⟨T, hT, S, hS, hcard, fun u hu' => ?_⟩
  intro n p hp hBp i hi hd
  obtain ⟨j, hj, hc⟩ := hu u hu' p hp hBp i hi hd
  exact h1 p n j hp hj hc

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1
