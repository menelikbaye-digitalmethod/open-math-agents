import OMAReductions.R_oeis_a229110_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Odd k-perfect numbers with k at least three need at least six distinct
prime factors. The finite Euler-product bound and the registered divisor-sum
bridge are proved here. Nonexistence in the remaining class stays open. -/

namespace OMA.R_oeis_a229110_R1_H2_R2

open scoped BigOperators


theorem geometric_abundancy_bound (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) ≤
      (p : ℚ) ^ e * ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hq : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hne : (p : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  induction e with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith
  | succ e ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) + (p : ℚ) ^ (e + 1) ≤
          (p : ℚ) ^ e * ((p : ℚ) / ((p : ℚ) - 1)) + (p : ℚ) ^ (e + 1) :=
        by simpa only [add_comm] using add_le_add_right ih ((p : ℚ) ^ (e + 1))
      _ = (p : ℚ) ^ (e + 1) * ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [pow_succ]
        field_simp [hne]
        ring

theorem sigma_euler_bound (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) ≤
      (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  have hfacQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast hfac
  have hs : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) =
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  rw [hs]
  calc
    (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) ≤
        ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p *
          ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact geometric_abundancy_bound p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = _ := by rw [Finset.prod_mul_distrib, hfacQ]

theorem five_odd_prime_euler_bound (F : Finset ℕ)
    (hprime : ∀ p ∈ F, Nat.Prime p) (htwo : ∀ p ∈ F, p ≠ 2) (hcard : F.card ≤ 5) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) < 3 := by
  have hpoint (p : ℕ) (hpF : p ∈ F) :
      (p : ℚ) / ((p : ℚ) - 1) ≤ (7 / 6 : ℚ) *
        (if p = 3 then (9 / 7 : ℚ) else 1) *
        (if p = 5 then (15 / 14 : ℚ) else 1) := by
    by_cases hp3 : p = 3
    · subst p; norm_num
    by_cases hp5 : p = 5
    · subst p; norm_num
    have hp := hprime p hpF
    have hp2 := htwo p hpF
    have hp7 : 7 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    simp only [if_neg hp3, if_neg hp5, mul_one]
    have hq7 : (7 : ℚ) ≤ p := by exact_mod_cast hp7
    apply (div_le_iff₀ (show (0 : ℚ) < p - 1 by linarith)).mpr
    linarith
  have hprod := Finset.prod_le_prod
    (fun p (hpF : p ∈ F) =>
      div_nonneg (Nat.cast_nonneg p)
        (show (0 : ℚ) ≤ (p : ℚ) - 1 by
          have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast (hprime p hpF).two_le
          linarith)) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const] at hprod
  have h3 : (∏ p ∈ F, if p = 3 then (9 / 7 : ℚ) else 1) ≤ 9 / 7 := by
    rw [Finset.prod_ite_eq']
    split <;> norm_num
  have h5 : (∏ p ∈ F, if p = 5 then (15 / 14 : ℚ) else 1) ≤ 15 / 14 := by
    rw [Finset.prod_ite_eq']
    split <;> norm_num
  have hpow : (7 / 6 : ℚ) ^ F.card ≤ (7 / 6 : ℚ) ^ 5 :=
    pow_le_pow_right₀ (by norm_num) hcard
  calc
    _ ≤ (7 / 6 : ℚ) ^ F.card * (9 / 7) * (15 / 14) := hprod.trans (by gcongr)
    _ ≤ (7 / 6 : ℚ) ^ 5 * (9 / 7) * (15 / 14) := by gcongr
    _ < 3 := by norm_num

theorem odd_five_sigma_bound (n : ℕ) (hn : Odd n) (hc : n.primeFactors.card ≤ 5) :
    ArithmeticFunction.sigma 1 n < 3 * n := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hprod := five_odd_prime_euler_bound n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp he => hn.not_two_dvd_nat (he ▸ (Nat.dvd_of_mem_primeFactors hp))) hc
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have h := (sigma_euler_bound n hn0).trans_lt (mul_lt_mul_of_pos_left hprod hnQ)
  have hQ : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) < 3 * (n : ℚ) := by
    simpa only [mul_comm] using h
  exact_mod_cast hQ


theorem registered_sigma_eq (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a229110.sigmaFun n = ArithmeticFunction.sigma 1 n := by
  have hf : (Finset.Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    constructor
    · intro hd
      obtain ⟨hI, hm⟩ := Finset.mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hm, hn⟩
    · intro hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩, ?_⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hd)
  unfold OMA.S_oeis_a229110.sigmaFun
  rw [hf, ArithmeticFunction.sigma_one_apply]

theorem verified_small : ∀ n : ℕ, Odd n → n.primeFactors.card ≤ 5 →
    OMA.S_oeis_a229110.sigmaFun n < 3 * n := by
  intro n hn hc
  rw [registered_sigma_eq n (by rintro rfl; norm_num at hn)]
  exact odd_five_sigma_bound n hn hc

/-- The small prime-factor class, proved above as verified_small. -/
def H1 : Prop := ∀ n : ℕ, Odd n → n.primeFactors.card ≤ 5 →
  OMA.S_oeis_a229110.sigmaFun n < 3 * n

/-- The remaining open class has at least six distinct prime factors. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ k → 6 ≤ n.primeFactors.card →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

theorem main : H1 → H2 → OMA.R_oeis_a229110_R1.H2 := by
  intro h1 h2 n k hn hk
  by_cases hc : n.primeFactors.card ≤ 5
  · intro he
    have hb := h1 n hn hc
    have hkn : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk
    omega
  · exact h2 n k hn hk (by omega)

end OMA.R_oeis_a229110_R1_H2_R2
