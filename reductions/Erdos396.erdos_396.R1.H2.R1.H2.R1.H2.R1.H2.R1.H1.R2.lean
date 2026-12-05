import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Large primes below the integer square root (`R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R2`)

The step asks for a positive proportion of integers in a family whose large prime factors `p`
satisfy a square bound `p ^ 2 ≤ x` for the relevant size `x`.

`H1` turns an integer square root bound into the square bound: if `p ≤ Nat.sqrt x` then
`p ^ 2 ≤ x`.

`H2` is the step with each square bound `p ^ 2 ≤ x` written as `p ≤ Nat.sqrt x`. By `H1` every
integer counted by `H2` is counted by the step, so `H2` gives the step. (The two bounds are in
fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Finset
open scoped Classical

/-- A number at most the integer square root of `x` has square at most `x`. -/
def H1 : Prop :=
  ∀ p x : ℕ, p ≤ Nat.sqrt x → p ^ 2 ≤ x

/-- The step with the square bounds written through the integer square root. -/
def H2 : Prop :=
  ∃ B : ℕ, 60 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ,
      36 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) <
        ((range T).filter (fun u =>
          let n := M * (B.factorial * (u + 1)) - 1
          ∀ i ∈ range 18,
            let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
            ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ≤ Nat.sqrt (n + n))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨B, hB, T, hT⟩ := h2
  refine ⟨B, hB, T, lt_of_lt_of_le hT (card_le_card ?_)⟩
  intro u hu
  rw [mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  intro n i hi q p hp hBp hd
  exact h1 _ _ (hu.2 i hi p hp hBp hd)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2
