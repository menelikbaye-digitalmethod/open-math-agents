import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: four to eight prime factors classified, nine or more open

The step is the bounded-exponent statement for unitary perfect numbers with at least four
distinct prime factors, stated with two structural facts as premises. Those premises are not
needed here. Write the unitary prime-power parts of a unitary perfect number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification in the line of Subbarao, Warren and Wall): the only unitary perfect
  number with between four and eight distinct prime factors is `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`.
  It is a finite statement: for each `k` from 4 to 8 the sorted pairwise coprime solutions of
  `∏ (1 + q_i) = 2 ∏ q_i` are enumerated by a bounded search, and the only one made of prime
  powers is `(3, 5, 7, 13, 64)`. Its exponent of `2` is `6`.
* `H2` (the open core): the bounded-exponent statement for unitary perfect numbers with at
  least nine distinct prime factors. It is a restriction of the step, so not stronger. The
  fifth known unitary perfect number has twelve distinct prime factors; whether there are
  infinitely many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2

/-- The only unitary perfect number with four to eight distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 8 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least nine prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2 _ _
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A 6, fun n hn hc => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 9 with h9 | h9
  · have hv : padicValNat 2 87360 = 6 := by
      rw [show (87360 : ℕ) = 2 ^ 6 * 1365 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [h1 n hn hc (by omega), hv]
    exact le_max_right _ _
  · exact le_trans (hA n hn h9) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R2
