import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Erdős 396, step `R2.H2.R2.H2.R2.H2.R1.H2`: a large last digit is already a carry

The step asks for few exceptional `t` such that, with `n = M (t + 1) - 1`, every prime
`B < p ≤ 2 k` dividing some `n - i` (`i ≤ k`) gives a carry `p ^ j ≤ 2 (n % p ^ j)` (`j ≥ 1`),
and every prime `p > 2 k` dividing some `n - i` gives a carry of the cofactor `(n - i) / p`.

* `H1` (a lemma, proved in a companion pull request): if `p ∣ n - i` with `i < p` and `i ≤ n`,
  then the last base-`p` digit of `n` is `i`; so when `p ≤ 2 i` the position `j = 1` is a carry:
  `p ^ 1 ≤ 2 (n % p ^ 1)`.
* `H2` (the remaining core): the step with the first clause asked only for the factors with
  `2 i < p`; the factors with `p ≤ 2 i` are paid for by `H1`, since `i ≤ k < B < p`.

Given `H1`, `H2` is equivalent to the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1

open Finset

/-- A last base-`p` digit `i` with `p ≤ 2 i` is a carry at position `1`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → p ≤ 2 * i → p ^ 1 ≤ 2 * (n % p ^ 1)

/-- The core with the medium-prime clause restricted to the factors with `2 i < p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i → 2 * i < p →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hs, hb⟩ := hgood t ht htE p hp hBp
  refine ⟨fun hle i hi hdvd => ?_, hb⟩
  by_cases h2i : 2 * i < p
  · exact hs hle i hi hdvd h2i
  · have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    exact ⟨1, le_refl 1, h1 _ p i (by omega) (by omega) hdvd (by omega)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1
