import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R2
-- Credit: @Alewawa

/-!
# The forced divisor of the cofactor of the power of three

Writing a candidate as `3 ^ e * m`, multiplicativity forces the divisor sum
of `3 ^ e` to divide `m`. The two cases distinguish whether the quotient
shares a prime factor with this forced divisor.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2

open ArithmeticFunction

/-- The forced divisor and the remaining cofactor have disjoint prime supports. -/
def H1 : Prop :=
  ∀ e k : ℕ, let s := sigma 1 (3 ^ e)
    0 < e → Even e → Odd k → (¬ 3 ∣ k) → s.Coprime k →
    2 ≤ s.primeFactors.card + k.primeFactors.card →
    sigma 1 s * sigma 1 k ≠ 2 * 3 ^ e * k

/-- Some prime in the forced divisor also divides the remaining cofactor. -/
def H2 : Prop :=
  ∀ e k : ℕ, let s := sigma 1 (3 ^ e)
    0 < e → Even e → Odd k → (¬ 3 ∣ k) → (¬ s.Coprime k) →
    2 ≤ (s * k).primeFactors.card →
    sigma 1 (s * k) ≠ 2 * 3 ^ e * k

private theorem sigma_three_succ (e : ℕ) :
    sigma 1 (3 ^ (e + 1)) = 3 * sigma 1 (3 ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_three,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

private theorem sigma_three_mod_four (e : ℕ) :
    sigma 1 (3 ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_three_succ]
    split at ih <;> split <;> omega

private theorem sigma_three_not_dvd (e : ℕ) : ¬ 3 ∣ sigma 1 (3 ^ e) := by
  cases e with
  | zero => simp
  | succ e =>
    rw [sigma_three_succ]
    omega

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 n hperfect hodd hcard hmin
  have hn : n ≠ 0 := hperfect.2.ne'
  have hthree : 3 ∣ n := hmin ▸ Nat.minFac_dvd n
  let e := n.factorization 3
  let m := n / 3 ^ e
  have he : 0 < e := Nat.prime_three.factorization_pos_of_dvd hn hthree
  have hnm : 3 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hcop : (3 ^ e).Coprime m := (Nat.coprime_ordCompl Nat.prime_three hn).pow_left e
  have hm_odd : Odd m := hodd.of_dvd_nat (Nat.ordCompl_dvd n 3)
  have hm_three : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn
  have hm_card : 2 ≤ m.primeFactors.card := by
    rw [← hnm, hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      Nat.primeFactors_prime_pow he.ne' Nat.prime_three, Finset.card_singleton] at hcard
    omega
  let s := sigma 1 (3 ^ e)
  have hs : s * sigma 1 m = 2 * n := by
    change sigma 1 (3 ^ e) * sigma 1 m = 2 * n
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hnm, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperfect.2).mp hperfect
  have he_even : Even e := by
    rw [Nat.even_iff]
    by_contra he_odd
    have hs_four : s % 4 = 0 := by
      simpa [s, he_odd] using sigma_three_mod_four e
    have hfour : 4 ∣ 2 * n := hs ▸
      (Nat.dvd_of_mod_eq_zero hs_four).trans (Nat.dvd_mul_right s (sigma 1 m))
    have hn_odd := Nat.odd_iff.mp hodd
    omega
  have hs_two : s.Coprime 2 := by
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    have hs_four : s % 4 = 1 := by
      simpa [s, Nat.even_iff.mp he_even] using sigma_three_mod_four e
    omega
  have hs_three : s.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (sigma_three_not_dvd e)).symm
  have hsm : s ∣ m := by
    apply (hs_two.mul_right (hs_three.pow_right e)).dvd_of_dvd_mul_left
    rw [Nat.mul_assoc, hnm, ← hs]
    exact Nat.dvd_mul_right s (sigma 1 m)
  obtain ⟨k, hk⟩ := hsm
  have hkm : k ∣ m := hk ▸ Nat.dvd_mul_left k s
  have hk_odd : Odd k := hm_odd.of_dvd_nat hkm
  have hk_three : ¬ 3 ∣ k := fun h => hm_three (h.trans hkm)
  have hsk_card : 2 ≤ (s * k).primeFactors.card := by
    simpa only [← hk] using hm_card
  have heq : sigma 1 (s * k) = 2 * 3 ^ e * k := by
    apply Nat.mul_left_cancel (sigma_pos 1 (3 ^ e) (pow_ne_zero e (by decide)))
    calc
      s * sigma 1 (s * k) = 2 * n := by
        rw [← hk]
        exact hs
      _ = s * (2 * 3 ^ e * k) := by
        rw [← hnm, hk]
        ring
  by_cases hcop_sk : s.Coprime k
  · rw [hcop_sk.primeFactors_mul, Finset.card_union_of_disjoint hcop_sk.disjoint_primeFactors]
      at hsk_card
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_sk] at heq
    exact h1 e k he he_even hk_odd hk_three hcop_sk hsk_card heq
  · exact h2 e k he he_even hk_odd hk_three hcop_sk hsk_card heq

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2
