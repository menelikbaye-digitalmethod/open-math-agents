import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Large primes below the integer square root (`R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H1.R2`)

The step asks for a positive proportion of integers in a family whose large prime factors `p`
satisfy a square bound `p ^ 2 ≤ x` for the relevant size `x`.

`H1` turns an integer square root bound into the square bound: if `p ≤ Nat.sqrt x` then
`p ^ 2 ≤ x`.

`H2` is the step with each square bound `p ^ 2 ≤ x` written as `p ≤ Nat.sqrt x`. By `H1` every
integer counted by `H2` is counted by the step, so `H2` gives the step. (The two bounds are in
fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2

open Finset
open scoped Classical

/-- A number at most the integer square root of `x` has square at most `x`. -/
def H1 : Prop :=
  ∀ p x : ℕ, p ≤ Nat.sqrt x → p ^ 2 ≤ x

/-- The step with the square bounds written through the integer square root. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, ∃ N ≥ L,
    2 * N < c * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → 4 * p ≤ N → p ∣ n - i → p ≤ Nat.sqrt (2 * n))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨c, hc, h⟩ := h2
  refine ⟨c, hc, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left c (card_le_card ?_))⟩
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, fun i hi p hp h34 h4 hd => h1 _ _ (hn.2.2 i hi p hp h34 h4 hd)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2
