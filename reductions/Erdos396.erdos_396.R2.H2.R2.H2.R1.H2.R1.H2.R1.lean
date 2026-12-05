import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 396, step `R2.H2.R2.H2.R1.H2.R1.H2`: the carry read on the cofactor alone

The step asks for few exceptional `t` such that, with `n = M (t + 1) - 1`, for each `i ≤ k` and
each prime `p > B` dividing `n - i`, either `p ≤ 2 i` or for some `j ≥ 1`
`p ^ (j + 1) ≤ 2 (p ((n - i) / p % p ^ j) + i)`.

* `H1` (a lemma, proved in a companion pull request): if `2 i < p`, then
  `p ^ (j + 1) ≤ 2 (p r + i)` holds exactly when `p ^ j ≤ 2 r`: both `p ^ (j + 1)` and `2 p r`
  are multiples of `p`, and the shift `2 i` is smaller than `p`.
* `H2` (the remaining core): the step with the second alternative stated without the shift:
  `p ^ j ≤ 2 ((n - i) / p % p ^ j)`, a carry of the cofactor `(n - i) / p` itself.

Given `H1`, `H2` is equivalent to the step; `main` uses `H1` when `p > 2 i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- A shift `2 i < p` does not change whether `p ^ (j + 1)` fits under `2 (p r + i)`. -/
def H1 : Prop :=
  ∀ p i r j : ℕ, 2 * i < p → (p ^ (j + 1) ≤ 2 * (p * r + i) ↔ p ^ j ≤ 2 * r)

/-- The exceptional-set bound with the carry condition on the cofactor alone. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
          p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  rcases hcarry t ht htE p hp hBp i hi hdvd with h0 | ⟨j, hj, hc⟩
  · exact Or.inl h0
  · by_cases hp2 : p ≤ 2 * i
    · exact Or.inl hp2
    · exact Or.inr ⟨j, hj, (h1 p i _ j (by omega)).mpr hc⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1
