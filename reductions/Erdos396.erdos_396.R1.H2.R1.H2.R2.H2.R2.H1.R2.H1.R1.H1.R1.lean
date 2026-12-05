import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Medium primes at most twice their cofactor (`R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R1.H1.R1`)

The step asks for a positive upper density of centres `m` such that every prime `p > 17` with
`4 p ≤ N` dividing a term `t` of the window `[m - 8, m + 9]` satisfies `p ^ 2 ≤ 2 t`.

`H1` is the cofactor form of that bound: if `p` divides `t` and `p ≤ 2 (t / p)`, then
`p ^ 2 ≤ 2 t`, because `t = p * (t / p)`.

`H2` is the step with the bound written in cofactor form `p ≤ 2 (t / p)`. By `H1` every centre
counted by `H2` is counted by the step, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1

open Finset
open scoped Classical

/-- A divisor that is at most twice its cofactor has square at most twice the number. -/
def H1 : Prop :=
  ∀ t p : ℕ, p ∣ t → p ≤ 2 * (t / p) → p ^ 2 ≤ 2 * t

/-- The step with each medium prime divisor at most twice its cofactor. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        4 * p ≤ N → p ∣ t → p ≤ 2 * (t / p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hC, h⟩ := h2
  refine ⟨C, hC, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, hm.2.2.1, fun t ht p hp h17 h4 hd => ?_⟩
  exact h1 t p hd (hm.2.2.2 t ht p hp h17 h4 hd)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1
