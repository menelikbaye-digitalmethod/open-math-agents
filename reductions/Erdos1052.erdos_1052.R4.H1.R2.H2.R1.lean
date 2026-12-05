import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2

-- Reduction Erdos1052.erdos_1052.R3.H2.R1 of Erdos1052.erdos_1052.R3.H2
-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R3.H2.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R4.H1.R2.H2.

/-!
# Erdős 1052, the exponent of 2: few prime factors classified, many prime factors open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number `n`, that
is every `n` with `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

The unitary perfect numbers are split by their number of distinct prime factors.

* `H1` (a classical finite classification, Subbarao and Warren 1966): a unitary perfect number
  with at most three distinct prime factors is `6`, `60` or `90`. With `a < b < c` the unitary
  prime-power parts, the equation `(1 + a) (1 + b) (1 + c) = 2 a b c` forces `a ≤ 3`, then
  `b ≤ 6`, and the remaining linear equation in `c` leaves `(2, 5, 9)` and `(3, 4, 5)` once
  coprimality is used; one or two parts give only `(2, 3)`. Their exponents of `2` are at most 2.
* `H2` (the open core): the exponent of `2` is bounded on unitary perfect numbers with at least
  four distinct prime factors. All known unitary perfect numbers beyond `90` (`87360` and the
  larger ones) have at least five; whether there are infinitely many is open, and so is this.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1

/-- Unitary perfect numbers with at most three distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 3 → n = 6 ∨ n = 60 ∨ n = 90

/-- The open core: bounded exponent of 2 once there are at least four prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A 2, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 4 with hc | hc
  · have h6 : padicValNat 2 6 = 1 := by
      rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    have h60 : padicValNat 2 60 = 2 := by
      rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    have h90 : padicValNat 2 90 = 1 := by
      rw [show (90 : ℕ) = 2 ^ 1 * 45 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rcases h1 n hn (by omega) with rfl | rfl | rfl <;> omega
  · exact le_trans (hA n hn hc) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1
