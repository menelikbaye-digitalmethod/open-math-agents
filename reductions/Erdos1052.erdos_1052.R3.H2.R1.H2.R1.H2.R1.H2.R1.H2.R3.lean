import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R3
-- Credit: @Salofe

/-!
# Erdős 1052: seven to nine prime factors excluded, ten or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least seven distinct prime factors. Write the unitary prime-power parts of a
unitary perfect number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2`
with `∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao, Warren and Wall; the nine-factor case is part of
  Wall's theorem of 1988): no unitary perfect number has seven, eight or nine distinct prime factors.
  It is a finite statement, proved for each number of parts by a bounded search over sorted
  pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i`.
* `H2` (the open core): the same bounded statement for unitary perfect numbers with at least ten
  distinct prime factors. It is a restriction of the step, so not stronger. Whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R3

/-- No unitary perfect number has seven, eight or nine distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn hc => hB n hn ?_⟩
  by_contra hlt
  exact h1 n hn hc (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R3
