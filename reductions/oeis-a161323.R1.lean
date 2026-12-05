import OMAStatements.S_oeis_a161323
import Mathlib

-- Reduction oeis-a161323.R1 of A161323: every perfect number other than 6 and 28 is 0 mod 8.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A161323 to odd perfect numbers
Credit: @loopstudioapp

Proved here: the even case. By Euclid and Euler an even perfect number is 2^k (2^(k+1) - 1) with
2^(k+1) - 1 prime. k = 0 gives 1, which is not prime, k = 1 gives 6, k = 2 gives 28, and for
k >= 3 the factor 2^k is divisible by 8. An odd number is never 0 mod 8.
Left: there is no odd perfect number, split by n mod 4: n = 1 mod 4 (H1) and n = 3 mod 4 (H2).
-/

namespace OMA.R_oeis_a161323_R1

def H1 : Prop := ∀ n : ℕ, Nat.Perfect n → n % 4 = 1 → False

def H2 : Prop := ∀ n : ℕ, Nat.Perfect n → n % 4 = 3 → False

open ArithmeticFunction Finset

open scoped sigma

-- Euclid-Euler, even direction, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean
-- (Aaron Anderson), which is not part of the Mathlib library itself.
lemma sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num


lemma eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

/-- **Perfect Number Theorem**: Euler's lemma that even perfect numbers can be factored as a
  power of two times a Mersenne prime. -/
lemma eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

/-- The Euclid-Euler lemma characterizing even perfect numbers -/

lemma even_case {n : ℕ} (hev : Even n) (hp : Nat.Perfect n) (h6 : n ≠ 6) (h28 : n ≠ 28) :
    n % 8 = 0 := by
  obtain ⟨k, hm, rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hp
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · exact absurd hm (by norm_num [mersenne])
    · exact absurd (by norm_num [mersenne]) h6
    · exact absurd (by norm_num [mersenne]) h28
  · have h8 : 8 ∣ 2 ^ k := by
      rw [show k = 3 + (k - 3) by omega, pow_add]
      exact Dvd.dvd.mul_right (by norm_num) _
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right h8 _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161323.main := by
  intro h1 h2 n hp h6 h28
  rcases Nat.even_or_odd n with hev | hodd
  · exact even_case hev hp h6 h28
  · have h := Nat.odd_iff.mp hodd
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h4 | h4
    · exact (h1 n hp h4).elim
    · exact (h2 n hp h4).elim

end OMA.R_oeis_a161323_R1
