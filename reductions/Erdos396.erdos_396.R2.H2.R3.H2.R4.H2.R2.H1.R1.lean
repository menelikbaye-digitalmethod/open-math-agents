import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
import Mathlib

/-!
# Smooth tuples indexed by residues (`R2.H2.R3.H2.R4.H2.R2.H1.R1`)

The step is a linear-density lower bound for the `t < T` such that, with
`n = M (t + 1) - 1`, every prime `p > B` dividing a block term `n - i` (`i ≤ k`) has
`p ^ 2 ≤ 2 n`.

`H1` identifies such a divisor by its residue: if `i < p`, `i ≤ n` and `p ∣ n - i`, then
`n % p = i`.

`H2` is the step with the divisibility `p ∣ n - i` replaced by the residue condition
`n % p = i`. Here `i ≤ k < 2 k + 2 ≤ B < p` and `n ≥ M - 1 > k ≥ i`, so by `H1` every `t`
counted by `H2` is counted by the step and `H2` gives the step. (The two conditions are in
fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1

open Finset
open scoped Classical

/-- A prime divisor `p` of `n - i` with `i < p` and `i ≤ n` leaves residue `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the block divisibility written as a residue condition. -/
def H2 : Prop :=
  ∀ k c : ℕ, 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t =>
            ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
              (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H1 := by
  intro h1 h2 k c hc
  obtain ⟨B₁, hB₁, h⟩ := h2 k c hc
  refine ⟨B₁, hB₁, fun B hB M hM hs => ?_⟩
  obtain ⟨T₁, hT⟩ := h B hB M hM hs
  refine ⟨T₁, fun T hT' => lt_of_lt_of_le (hT T hT') (card_le_card ?_)⟩
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, fun p hp hBp i hi hdvd => ht.2 p hp hBp i hi ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact h1 _ p i (by omega) (by omega) hdvd

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R1
