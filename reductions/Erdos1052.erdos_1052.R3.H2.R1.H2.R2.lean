import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: four, five and six prime factors classified, seven or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least four distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (a classification after Subbarao and Warren 1966 and later work): the only unitary
  perfect number with four, five or six distinct prime factors is
  `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`. In sorted integers `2 ≤ q_1 < ... < q_k` the equation has
  33 solutions for `k = 4`, 674 for `k = 5` and 39,849 for `k = 6`, and exactly one of all of
  them, `(3, 5, 7, 13, 64)`, is pairwise coprime. Its exponent of `2` is `6`.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least seven distinct prime factors. It is a restriction of the step, so not stronger. Wall
  showed that any further unitary perfect number has many more prime factors (the fifth known
  one has twelve); whether there are infinitely many unitary perfect numbers is open, and so is
  this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2

/-- The only unitary perfect number with four, five or six distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 6 → n = 87360

/-- The open core: bounded exponent of 2 once there are at least seven prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A 6, fun n hn hc => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 7 with h7 | h7
  · have hv : padicValNat 2 87360 = 6 := by
      rw [show (87360 : ℕ) = 2 ^ 6 * 1365 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [h1 n hn hc (by omega), hv]
    exact le_max_right _ _
  · exact le_trans (hA n hn h7) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
