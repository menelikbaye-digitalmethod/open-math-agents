import OMAStatements.S_oeis_a074766
import Mathlib

namespace OMA.R_oeis_a074766_R2

def H1 : Prop := ∀ m : ℕ, 5393 ≤ m → (m : ℝ) / (Real.log m - 1) ≤ (Nat.primeCounting m : ℝ)

def H2 : Prop := ∀ m : ℕ, 60184 ≤ m → (Nat.primeCounting m : ℝ) * (Real.log m - 11 / 10) ≤ m

def H3 : Prop := ∀ n : ℕ, Nat.nth Nat.Prime n < 60184 →
  Nat.nth Nat.Prime (2 * n + 1) < 2 * Nat.nth Nat.Prime n + 2 * n + 2

theorem exp_eleven_le : Real.exp 11 ≤ 60184 := by
  have h := Real.exp_one_lt_d9
  calc Real.exp 11 = Real.exp 1 ^ 11 := by
        rw [← Real.exp_nat_mul]
        norm_num
    _ ≤ (2.7182818286 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 11
    _ ≤ 60184 := by norm_num

theorem real_bound {P N L Ly : ℝ} (hN : 1 ≤ N) (hL : 11 ≤ L) (hA : N * (L - 11 / 10) ≤ P)
    (hLy : Ly ≤ Real.log 2 + L + N / P) : (2 * N - 1) * (Ly - 1) < 2 * P + 2 * N - 1 := by
  have hN0 : 0 < N := by linarith
  have hP : 0 < P := by nlinarith
  have hr : N / P ≤ 10 / 99 := by
    rw [div_le_iff₀ hP]
    nlinarith
  have hlog2 := Real.log_two_lt_d9
  have hD : Ly - 1 ≤ L - 1 / 5 := by
    have : (0.6931471808 : ℝ) + 10 / 99 ≤ 4 / 5 := by norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * N - 1 by linarith)
  nlinarith

theorem analytic (h1 : H1) (h2 : H2) (k : ℕ) (hk : 60184 ≤ Nat.nth Nat.Prime k) :
    Nat.nth Nat.Prime (2 * k + 1) < 2 * Nat.nth Nat.Prime k + 2 * k + 2 := by
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  generalize Nat.nth Nat.Prime k = p at hk hp hc ⊢
  have hpc : Nat.primeCounting p = k + 1 := by
    change Nat.count Nat.Prime (p + 1) = k + 1
    rw [Nat.count_succ, if_pos hp, hc]
  have hpR : (60184 : ℝ) ≤ p := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 11 ≤ Real.log p := (Real.le_log_iff_exp_le hp0).mpr (exp_eleven_le.trans hpR)
  have hA : ((k : ℝ) + 1) * (Real.log p - 11 / 10) ≤ p := by
    have := h2 p hk
    rw [hpc] at this
    exact_mod_cast this
  have hy1 := h1 (2 * p + 2 * k + 1) (by omega)
  have hyc : Nat.primeCounting (2 * p + 2 * k + 1) = Nat.count Nat.Prime (2 * p + 2 * k + 2) := rfl
  rw [hyc] at hy1
  have hy0 : (0 : ℝ) < ((2 * p + 2 * k + 1 : ℕ) : ℝ) := by positivity
  have hyle : (((2 * p + 2 * k + 1 : ℕ) : ℝ)) ≤ 2 * (p : ℝ) * (1 + ((k : ℝ) + 1) / p) := by
    push_cast
    field_simp
    linarith
  have hr0 : (0 : ℝ) < 1 + ((k : ℝ) + 1) / p := by positivity
  have hLy : Real.log ((2 * p + 2 * k + 1 : ℕ) : ℝ) ≤
      Real.log 2 + Real.log p + ((k : ℝ) + 1) / p := by
    calc Real.log ((2 * p + 2 * k + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * (p : ℝ) * (1 + ((k : ℝ) + 1) / p)) := Real.log_le_log hy0 hyle
      _ = Real.log 2 + Real.log p + Real.log (1 + ((k : ℝ) + 1) / p) := by
        rw [Real.log_mul (by positivity) hr0.ne', Real.log_mul (by norm_num) hp0.ne']
      _ ≤ Real.log 2 + Real.log p + ((k : ℝ) + 1) / p := by
        have := Real.log_le_sub_one_of_pos hr0
        linarith
  have hpy : (p : ℝ) ≤ ((2 * p + 2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hLp : Real.log p ≤ Real.log ((2 * p + 2 * k + 1 : ℕ) : ℝ) := Real.log_le_log hp0 hpy
  have hden : (0 : ℝ) < Real.log ((2 * p + 2 * k + 1 : ℕ) : ℝ) - 1 := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hreal := real_bound (P := p) (N := (k : ℝ) + 1) (L := Real.log p)
    (Ly := Real.log ((2 * p + 2 * k + 1 : ℕ) : ℝ)) (by linarith) hL hA hLy
  apply Nat.nth_lt_of_lt_count
  by_contra hcon
  have hcnt : (Nat.count Nat.Prime (2 * p + 2 * k + 2) : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    exact_mod_cast not_lt.mp hcon
  have hdiv := hy1.trans hcnt
  rw [div_le_iff₀ hden] at hdiv
  push_cast at hdiv hreal
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a074766.main := by
  intro h1 h2 h3 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hkey : Nat.nth Nat.Prime (2 * k + 1) < 2 * Nat.nth Nat.Prime k + 2 * k + 2 := by
    by_cases hlt : Nat.nth Nat.Prime k < 60184
    · exact h3 k hlt
    · exact analytic h1 h2 k (not_lt.mp hlt)
  have e1 : OMA.S_oeis_a074766.prime (2 * (k + 1)) = Nat.nth Nat.Prime (2 * k + 1) := by
    unfold OMA.S_oeis_a074766.prime
    congr 1
  have e2 : OMA.S_oeis_a074766.prime (k + 1) = Nat.nth Nat.Prime k := by
    unfold OMA.S_oeis_a074766.prime
    congr 1
  rw [e1, e2]
  push_cast
  omega

end OMA.R_oeis_a074766_R2
