import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# Large primes below the integer square root (`R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R3`)

The step asks for a positive proportion of integers in a family whose large prime factors `p`
satisfy a square bound `p ^ 2 ≤ x` for the relevant size `x`.

`H1` turns an integer square root bound into the square bound: if `p ≤ Nat.sqrt x` then
`p ^ 2 ≤ x`.

`H2` is the step with each square bound `p ^ 2 ≤ x` written as `p ≤ Nat.sqrt x`. By `H1` every
integer counted by `H2` is counted by the step, so `H2` gives the step. (The two bounds are in
fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R3

open Finset
open scoped Classical

/-- A number at most the integer square root of `x` has square at most `x`. -/
def H1 : Prop :=
  ∀ p x : ℕ, p ≤ Nat.sqrt x → p ^ 2 ≤ x

/-- The step with the square bounds written through the integer square root. -/
def H2 : Prop :=
  ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*((range N).filter (fun n =>
    18≤n ∧ ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p≤Nat.sqrt n)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨D, hD, h⟩ := h2
  refine ⟨D, hD, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left D (card_le_card ?_))⟩
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, fun p hp hd => h1 _ _ (hn.2.2 p hp hd)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R3
