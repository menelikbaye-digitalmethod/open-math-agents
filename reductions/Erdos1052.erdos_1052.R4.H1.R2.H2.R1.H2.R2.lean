import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1 of Erdos1052.erdos_1052.R3.H2.R1.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R4.H1.R2.H2.R1.H2.

/-!
# Erdős 1052, the exponent of 2: four prime factors excluded, five or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least four distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classical classification step, Subbarao and Warren 1966): no unitary perfect number
  has exactly four distinct prime factors. The equation `(1 + a) (1 + b) (1 + c) (1 + d) =
  2 a b c d` has exactly 33 solutions in integers `2 ≤ a < b < c < d` (the largest entry is
  `255`), and none of them consists of pairwise coprime prime powers.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least five distinct prime factors. It is a restriction of the step, so not stronger. The
  smallest such number is `87360 = 3 * 5 * 7 * 13 * 64`; finiteness of the unitary perfect
  numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R2

/-- No unitary perfect number has exactly four distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 4

/-- The open core: bounded exponent of 2 once there are at least five prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hc => ?_⟩
  have h4 := h1 n hn
  exact hA n hn (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R2
