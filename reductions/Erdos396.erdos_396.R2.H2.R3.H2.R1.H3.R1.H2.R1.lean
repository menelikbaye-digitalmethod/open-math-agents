import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1
import Mathlib

/-!
# Dropping the last digit from the carry condition (`Erdos396.R2.H2.R3.H2.R1.H3.R1.H2.R1`)

The step asks for `B ≥ 2 k + 2`, `T` and a small exceptional set `E` such that, with
`n = M (t + 1) - 1`, every prime `p > B` dividing a factor `n - i` (`i ≤ k`) satisfies
`p ^ (j + 1) ≤ 2 (p r + i)` for some `j ≥ 1`, where `r = (n - i) / p % p ^ j`.

When `2 i < p`, the last digit `i` cannot affect this comparison:
`p ^ (j + 1) ≤ 2 (p r + i) ↔ p ^ j ≤ 2 r`. This is `H1` (here `2 i ≤ 2 k < B < p`).

`H2` is the step with the carry condition stated on the cofactor `c = (n - i) / p` alone:
`p ^ j ≤ 2 (c % p ^ j)` for some `j ≥ 1`, a carry of `c + c` in base `p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1

open Finset

/-- For `2 i < p`, `p ^ (j + 1) ≤ 2 (p r + i)` holds exactly when `p ^ j ≤ 2 r`. -/
def H1 : Prop :=
  ∀ p r i j : ℕ, 2 * i < p → (p ^ (j + 1) ≤ 2 * (p * r + i) ↔ p ^ j ≤ 2 * r)

/-- The exceptional-set bound with a carry of the cofactor `(n - i) / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  obtain ⟨j, hj, hc⟩ := hcarry t ht htE p hp hBp i hi hdvd
  exact ⟨j, hj, (h1 p _ i j (by omega)).mpr hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1
