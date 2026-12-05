import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-!
# The residue of `n` modulo `p ^ (j + 1)` through the cofactor (`Erdos396.R2.H2.R3.H2.R1.H3.R1`)

The step asks for `B ≥ 2 k + 2`, `T` and a small exceptional set `E` such that, with
`n = M (t + 1) - 1`, every prime `p > B` dividing a factor `n - i` (`i ≤ k`) has a carry at
some position `j ≥ 2`: `p ^ j ≤ 2 (n % p ^ j)`.

When `p ∣ n - i` with `i < p`, write `n = p c + i` with `c = (n - i) / p`. Then the residue of
`n` modulo `p ^ (j + 1)` is `p (c % p ^ j) + i`. This is `H1`.

`H2` is the step in that form: for some `j ≥ 1`,
`p ^ (j + 1) ≤ 2 (p ((n - i) / p % p ^ j) + i)`. The carry condition is read off the residue of
the cofactor `(n - i) / p` and the shift `i` alone.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1

open Finset

/-- If `p ∣ n - i` with `i < p`, then `n % p ^ (j + 1) = p * ((n - i) / p % p ^ j) + i`. -/
def H1 : Prop :=
  ∀ n p i j : ℕ, i < p → i ≤ n → p ∣ n - i →
    n % p ^ (j + 1) = p * ((n - i) / p % p ^ j) + i

/-- The exceptional-set bound with the carry condition read through the cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧
          p ^ (j + 1) ≤ 2 * (p * ((M * (t + 1) - 1 - i) / p % p ^ j) + i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H3 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  obtain ⟨j, hj, hc⟩ := hcarry t ht htE p hp hBp i hi hdvd
  refine ⟨j + 1, by omega, ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  rw [h1 (M * (t + 1) - 1) p i j (by omega) (by omega) hdvd]
  exact hc

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1
