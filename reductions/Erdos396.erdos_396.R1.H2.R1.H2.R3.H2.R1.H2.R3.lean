import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# A carry position is automatically below `log_p (2 n)` (`Erdos396.R1.H2.R1.H2.R3.H2.R1.H2.R3`)

The step asks for arbitrarily large `d` and scales `N` such that a positive proportion of the
`n < N` have, for every prime `p` with `N < p ^ d` dividing some `n - i` (`i < 18`), a carry
`p ^ j ≤ 2 (n % p ^ j)` at a position `1 ≤ j ≤ log_p (2 n)`.

`H1`: any carry position satisfies `j ≤ log_p (2 n)`, because `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step without the upper bound `j ≤ log_p (2 n)` on the carry position. Its counted
set is the same, so the density bound transfers.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3

open Finset
open scoped Classical

/-- A carry position `j` (with `p ^ j ≤ 2 (n % p ^ j)`) satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, 1 < p → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The density statement with the carry position only bounded below. -/
def H2 : Prop :=
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 d₀
  obtain ⟨d, hd, h⟩ := h2 d₀
  refine ⟨d, hd, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left d (Finset.card_le_card ?_))⟩
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  obtain ⟨hnN, h18, hc⟩ := hn
  refine ⟨hnN, h18, fun p hp hpd i hi hpi => ?_⟩
  obtain ⟨j, hj, hpj⟩ := hc p hp hpd i hi hpi
  exact ⟨j, hj, h1 p n j hp.one_lt hpj, hpj⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3
