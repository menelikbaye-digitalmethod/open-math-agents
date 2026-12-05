import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3
-- Credit: @Salofe

/-!
# Erdős 1052: four to nine prime factors classified, ten or more open

The step is the bounded-exponent statement for unitary perfect numbers with at least four
distinct prime factors, stated with two structural facts as premises that are not needed here. Write the unitary prime-power parts of a
unitary perfect number as `q_1, ..., q_k`; they are pairwise coprime prime powers at least `2`
with `∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao, Warren and Wall; the nine-factor case is part of
  Wall's theorem of 1988): the only unitary perfect number with between four and nine distinct prime factors is
  `87360 = 2 ^ 6 * 3 * 5 * 7 * 13` (four impossible, five gives 87360, six to nine impossible).
  It is a finite statement, proved for each number of parts by a bounded search over sorted
  pairwise coprime solutions of `∏ (1 + q_i) = 2 ∏ q_i`.
* `H2` (the open core): the same bounded statement for unitary perfect numbers with at least ten
  distinct prime factors. It is a restriction of the step, so not stronger. Whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3

/-- The only unitary perfect number with four to nine distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least ten prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2 _ _
  obtain ⟨B, hB⟩ := h2
  refine ⟨max B 6, fun n hn hc => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 10 with h10 | h10
  · have hv : padicValNat 2 87360 = 6 := by
      rw [show (87360 : ℕ) = 2 ^ 6 * 1365 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [h1 n hn hc (by omega), hv]
    exact le_max_right _ _
  · exact le_trans (hB n hn h10) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3
