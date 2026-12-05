import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
import Mathlib

/-!
# The carry clause indexed by residues (`R2.H2.R3.H2.R4.H2.R2.H2.R1`)

The step bounds the number of smooth tuples by a constant times the number that also pass the
carry clause: with `n = M (t + 1) - 1`, every prime `p > B` with `p ^ 2 ≤ n` dividing a block
term `n - i` (`i ≤ k`) gives a carry of `n + n` at some place `j ≥ 2`.

`H1` identifies such a divisor by its residue: if `i < p`, `i ≤ n` and `p ∣ n - i`, then
`n % p = i`.

`H2` is the step with the divisibility `p ∣ n - i` in the carry clause replaced by the residue
condition `n % p = i` (the smooth-tuple condition is unchanged). Here
`i ≤ k < 2 k + 2 ≤ B < p` and `n ≥ M - 1 > k ≥ i`, so by `H1` every `t` counted on the right
of `H2` is counted on the right of the step, and `H2` gives the step. (The two forms of the
clause are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1

open Finset
open scoped Classical

/-- A prime divisor `p` of `n - i` with `i < p` and `i ≤ n` leaves residue `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the carry clause indexed by the residue of `n` modulo `p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c B₂ : ℕ, 1 ≤ c ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        c * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            (M * (t + 1) - 1) % p = i →
              ∃ j : ℕ, 2 ≤ j ∧
                p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨c, B₂, hc, hB₂, h⟩ := h2 k
  refine ⟨c, B₂, hc, hB₂, fun B hB M hM hs => ?_⟩
  obtain ⟨T₂, hT⟩ := h B hB M hM hs
  refine ⟨T₂, fun T hT' => (hT T hT').trans (Nat.mul_le_mul_left c (card_le_card ?_))⟩
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, ht.2.1, fun p hp hBp hsq i hi hdvd => ht.2.2 p hp hBp hsq i hi ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact h1 _ p i (by omega) (by omega) hdvd

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1
