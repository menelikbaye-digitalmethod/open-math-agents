import OMAStatements.S_oeis_a002385
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.Nat.Digits.Lemmas

-- Reduction oeis-a002385.R2 of A002385: Palindromic primes.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What this split adds: if p is a palindromic prime and its index q = primeCounting p is
-- a palindromic prime, then the decimal lengths of p and q cannot be equal once p has at
-- least 15 digits.  The proof uses Chebyshev's explicit upper bound
-- pi(x) <= 2 * log 4 * x / log x + sqrt x (Mathlib: Chebyshev.pi_le_log4_mul_div):
-- a d-digit p < 10^d gives pi(p) < 10^(d-1) for d >= 15, so pi(p) cannot have d digits.
-- Thus the equal-length case is reduced to the finite range digits(p) <= 13 (H1),
-- and the different-length case remains open (H2).

namespace OMA.R_oeis_a002385_R2

open OMA.S_oeis_a002385

lemma pc_lt_pow {p d : ℕ} (hp : 2 ≤ p) (hd : (Nat.digits 10 p).length = d) (h15 : 15 ≤ d) :
    Nat.primeCounting p < 10 ^ (d - 1) := by
  subst hd
  set L := (Nat.digits 10 p).length with hL
  have hL15 : 15 ≤ L := h15
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have hplt : p < 10 ^ L := by
    simpa [hL] using Nat.lt_base_pow_length_digits (b := 10) (m := p) (by norm_num)
  have hLsub : L - 1 < L := by omega
  have hpge : 10 ^ (L - 1) ≤ p := by
    have h := (Nat.lt_digits_length_iff (b := 10) (k := L - 1) (by norm_num) p).mp
      (by simpa [hL] using hLsub)
    simpa [hL] using h
  have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp0
  have hp1R : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp1
  have hcheb : ((Nat.primeCounting p : ℕ) : ℝ) ≤
      Real.log 4 * (p:ℝ) / Real.log (Real.sqrt (p:ℝ)) + Real.sqrt (p:ℝ) := by
    have h := Chebyshev.pi_le_log4_mul_div (x := (p:ℝ)) hp1R
    simpa using h
  have hpRlt : (p:ℝ) < (10:ℝ)^L := by exact_mod_cast hplt
  have hpRge : (10:ℝ)^(L-1) ≤ (p:ℝ) := by exact_mod_cast hpge
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_ge : ((L:ℝ) - 1) * Real.log 10 ≤ Real.log (p:ℝ) := by
    have h := Real.log_le_log (show (0:ℝ) < (10:ℝ)^(L-1) by positivity) hpRge
    rw [Real.log_pow] at h
    have hcast : ((L - 1 : ℕ) : ℝ) = (L:ℝ) - 1 := by
      have h1L : 1 ≤ L := by omega
      push_cast [h1L]
      ring
    rwa [hcast] at h
  have hL15R : (15:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL15
  have hdenpos : (0:ℝ) < (L:ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log (p:ℝ) := by
    nlinarith [hlog_ge, hlog10, hdenpos]
  have hlog_ne : Real.log (p:ℝ) ≠ 0 := ne_of_gt hlog_pos
  have hdenlog : 0 < ((L:ℝ) - 1) * Real.log 10 := mul_pos hdenpos hlog10
  have hlogsqrt : Real.log (Real.sqrt (p:ℝ)) = Real.log (p:ℝ) / 2 := Real.log_sqrt (le_of_lt hpR)
  have hfirst : Real.log 4 * (p:ℝ) / Real.log (Real.sqrt (p:ℝ))
      = 2 * Real.log 4 * (p:ℝ) / Real.log (p:ℝ) := by
    rw [hlogsqrt]
    field_simp
  have hterm1 : 2 * Real.log 4 * (p:ℝ) / Real.log (p:ℝ)
      < 2 * Real.log 4 * (10:ℝ)^L / (((L:ℝ) - 1) * Real.log 10) := by
    rw [div_lt_div_iff₀ hlog_pos hdenlog]
    have hA : 2 * Real.log 4 * (p:ℝ) < 2 * Real.log 4 * (10:ℝ)^L := by
      have h2p : 0 < 2 * Real.log 4 := by positivity
      exact mul_lt_mul_of_pos_left hpRlt h2p
    have hstep := mul_lt_mul_of_pos_right hA hdenlog
    have hC : 0 < 2 * Real.log 4 * (10:ℝ)^L := by positivity
    have hstep2 := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hC)
    linarith
  have hlog4_lt : Real.log 4 < 1.3862943616 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    nlinarith [Real.log_two_lt_d9]
  have hlog10_gt : (2.3025850926 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hA205 : 2 * Real.log 4 / Real.log 10 < 1.205 := by
    rw [div_lt_iff₀ hlog10]
    nlinarith
  have hterm2 : 2 * Real.log 4 * (10:ℝ)^L / (((L:ℝ) - 1) * Real.log 10)
      < 1.205 * (10:ℝ)^L / ((L:ℝ) - 1) := by
    have hpowpos : (0:ℝ) < (10:ℝ)^L := by positivity
    have hA' : 2 * Real.log 4 < 1.205 * Real.log 10 := (div_lt_iff₀ hlog10).mp hA205
    have h1 := mul_lt_mul_of_pos_right hA' hpowpos
    have h2 := mul_lt_mul_of_pos_right h1 hdenpos
    rw [div_lt_div_iff₀ hdenlog hdenpos]
    nlinarith [h2]
  have hsqrt_le : Real.sqrt (p:ℝ) ≤ (10:ℝ)^(L-2) := by
    have hy : (0:ℝ) ≤ (10:ℝ)^(L-2) := by positivity
    have hsq : (p:ℝ) < ((10:ℝ)^(L-2))^2 := by
      have hpow2 : ((10:ℝ)^(L-2))^2 = (10:ℝ)^((L-2)*2) := by
        rw [pow_mul]
      have hexp : (L-2)*2 = 2*L - 4 := by omega
      rw [hpow2, hexp]
      have hle : (10:ℝ)^L ≤ (10:ℝ)^(2*L-4) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      linarith [hpRlt, hle]
    have h := Real.sqrt_lt_sqrt (by positivity : (0:ℝ) ≤ (p:ℝ)) hsq
    rw [Real.sqrt_sq hy] at h
    exact le_of_lt h
  have hineq : 1.205 * (10:ℝ)^L / ((L:ℝ) - 1) + (10:ℝ)^(L-2) < (10:ℝ)^(L-1) := by
    have hL14 : (14:ℝ) ≤ (L:ℝ) - 1 := by linarith
    have hpz : (0:ℝ) < (10:ℝ)^(L-2) := by positivity
    have e1 : (10:ℝ)^L = (10:ℝ)^(L-2) * 100 := by
      rw [show L = (L-2)+2 by omega, pow_add]
      norm_num
    have e2 : (10:ℝ)^(L-1) = (10:ℝ)^(L-2) * 10 := by
      rw [show L-1 = (L-2)+1 by omega, pow_succ]
    have hmul : 14 * (10:ℝ)^(L-2) ≤ ((L:ℝ)-1) * (10:ℝ)^(L-2) :=
      mul_le_mul_of_nonneg_right hL14 (le_of_lt hpz)
    have h1b : 1.205 * ((10:ℝ)^(L-2) * 100) / ((L:ℝ) - 1) ≤ 8.61 * (10:ℝ)^(L-2) := by
      rw [div_le_iff₀ hdenpos]
      nlinarith [hmul, hpz]
    rw [e1, e2]
    linarith [h1b, hpz]
  have hfin : ((Nat.primeCounting p : ℕ) : ℝ) < (10:ℝ)^(L-1) := by
    have h1 := hcheb
    rw [hfirst] at h1
    linarith [h1, hterm1, hterm2, hsqrt_le, hineq]
  exact_mod_cast hfin

private theorem prefixCheck : ∀ p < 100,
    (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting) ↔ p=3 ∨ p=5 ∨ p=11 := by
  simp only [IsPalindromicPrime]
  decide +kernel

private theorem oddLength {p : ℕ} (hp : IsPalindromicPrime p) (hgt : 11 < p) :
    Odd (Nat.digits 10 p).length := by
  rcases Nat.even_or_odd (Nat.digits 10 p).length with he | ho
  · have hd := Nat.eleven_dvd_of_palindrome hp.2 he
    have h := (hp.1.dvd_iff_eq (by decide : (11:ℕ) ≠ 1)).mp hd
    omega
  · exact ho

def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    (Nat.digits 10 p).length = (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≤ 13 → False

def H2 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002385.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hs : p < 100
  · exact prefixCheck p hs
  · constructor
    · intro hp
      exfalso
      have hp100 : 100 ≤ p := by omega
      have hp11 : 11 < p := by omega
      have hq11 : 11 < p.primeCounting :=
        lt_of_lt_of_le (by decide +kernel : 11 < Nat.primeCounting 100)
          (Nat.monotone_primeCounting (by omega))
      have hdodd := oddLength hp.1 hp11
      have heodd := oddLength hp.2 hq11
      by_cases heq : (Nat.digits 10 p).length = (Nat.digits 10 p.primeCounting).length
      · by_cases hle : (Nat.digits 10 p).length ≤ 13
        · exact h1 p hp100 hp.1 hp.2 heq hle
        · have hgt : 13 < (Nat.digits 10 p).length := by omega
          have h15 : 15 ≤ (Nat.digits 10 p).length := by
            rcases hdodd with ⟨k, hk⟩
            omega
          have hlt := pc_lt_pow (d := (Nat.digits 10 p).length) (by omega : 2 ≤ p) rfl h15
          have hd1 : (Nat.digits 10 p).length - 1 < (Nat.digits 10 p.primeCounting).length := by omega
          have hge : 10 ^ ((Nat.digits 10 p).length - 1) ≤ p.primeCounting :=
            (Nat.lt_digits_length_iff (b := 10) (k := (Nat.digits 10 p).length - 1)
              (by norm_num) p.primeCounting).mp hd1
          omega
      · exact h2 p hp100 hp.1 hp.2 hdodd heodd heq
    · omega

end OMA.R_oeis_a002385_R2
