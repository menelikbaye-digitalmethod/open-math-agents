import OMAReductions.R_OeisA7918_conjecture2_R2
import Mathlib

/-!
Reduction of the Rosser–Schoenfeld lower bound `n / log n ≤ π(n)` for `n ≥ 17`
(Rosser–Schoenfeld 1962, (3.5)).

For `x ≥ 9·10^7` we assume the explicit Chebyshev bound `|θ(x) - x| ≤ x / log³ x`
(Dusart, Estimates of some functions over primes without R.H., 2010, Theorem 5.2); the same
statement is the hypothesis `Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H1`, so one
proof of it serves both. Splitting `log n = log p + log (n / p)` over the primes `p ≤ n` gives
`π(n) log n ≥ θ(n) + log 2 · π(n / 2)`, and Chebyshev's bound in Mathlib (`Chebyshev.pi_ge`) gives
`π(m) log m ≥ m log 2 - log (m + 1)`. With the bound for `θ(n)` this yields `π(n) ≥ n / log n` for
`n ≥ 9·10^7`, because the extra term `log 2 · π(n / 2)` (about `0.24 n / log n`) exceeds the error
`n / log³ n`. The range `17 ≤ n < 9·10^7` is a finite computation and stays a separate hypothesis
(checked numerically: the smallest relative margin there is 6%).
-/

namespace OMA.R_OeisA7918_conjecture2_R2_H2_R1

open Real Finset Nat Chebyshev

/-- Dusart's explicit Chebyshev bound (2010, Theorem 5.2) from `9·10^7` on. -/
def H1 : Prop := ∀ x : ℝ, 90000000 ≤ x →
  |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

/-- The finite range below `9·10^7`. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n → n < 90000000 →
  (n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)

lemma pi_mul_log_ge (n : ℕ) :
    Chebyshev.theta n + Real.log 2 * (Nat.primeCounting (n / 2) : ℝ) ≤
      (Nat.primeCounting n : ℝ) * Real.log n := by
  rw [theta_eq_sum_primesLE_log, ← primesLE_card_eq_primeCounting,
    ← primesLE_card_eq_primeCounting]
  have hsplit : (#(primesLE n) : ℝ) * Real.log n =
      ∑ p ∈ primesLE n, Real.log p + ∑ p ∈ primesLE n, (Real.log n - Real.log p) := by
    rw [← sum_add_distrib]
    simp
  rw [hsplit]
  gcongr
  have hsub : primesLE (n / 2) ⊆ primesLE n := primesLE_mono (Nat.div_le_self n 2)
  calc Real.log 2 * (#(primesLE (n / 2)) : ℝ)
      = ∑ p ∈ primesLE (n / 2), Real.log 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ primesLE (n / 2), (Real.log n - Real.log p) := by
        apply sum_le_sum
        intro p hp
        have h2 := two_le_of_mem_primesLE hp
        have hle := le_of_mem_primesLE hp
        have h2p : ((2 * p : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * p ≤ n)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have := Real.log_le_log (by positivity) h2p
        rw [Nat.cast_mul, Real.log_mul (by norm_num) hp0.ne'] at this
        push_cast at this
        linarith
    _ ≤ ∑ p ∈ primesLE n, (Real.log n - Real.log p) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have hle := le_of_mem_primesLE hp
        have h2 := two_le_of_mem_primesLE hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have := Real.log_le_log hp0 (Nat.cast_le.mpr hle)
        linarith

lemma theta_le_pi_mul_log (m : ℕ) :
    Chebyshev.theta m ≤ (Nat.primeCounting m : ℝ) * Real.log m :=
  (theta_le_psi _).trans (psi_le_primeCounting_mul_log m)

lemma log_big {x : ℝ} (hx : 90000000 ≤ x) : 18 ≤ Real.log x := by
  have he : Real.exp 18 < 90000000 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 18 = Real.exp 1 ^ 18 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 18 < 2.7182818286 ^ 18 := by gcongr
      _ < 90000000 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem large (h1 : H1) (n : ℕ) (hn : 90000000 ≤ n) :
    (n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ) := by
  set m := n / 2 with hm
  have hm2 : 2 ≤ m := by omega
  have hnR : (90000000 : ℝ) ≤ n := by exact_mod_cast hn
  have h2m : (n : ℝ) ≤ 2 * m + 1 := by
    have : n ≤ 2 * m + 1 := by omega
    exact_mod_cast this
  have hmn : (m : ℝ) + 1 ≤ n := by
    have : m + 1 ≤ n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) < m := by
    have : 1 < m := by omega
    exact_mod_cast this
  set L := Real.log n with hL
  have hL18 : 18 ≤ L := log_big hnR
  have hlL : Real.log m ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hl1 : Real.log (m + 1) ≤ L := Real.log_le_log (by linarith) hmn
  have hlm0 : 0 < Real.log m := Real.log_pos hm1
  have tn := (abs_le.mp (h1 n hnR)).1
  rw [← hL] at tn
  have key := pi_mul_log_ge n
  rw [← hm, ← hL] at key
  have pg := Chebyshev.pi_ge m
  rw [div_le_iff₀ hlm0] at pg
  have hL0 : 0 < L := by linarith
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hpm0 : (0 : ℝ) ≤ (Nat.primeCounting m : ℝ) := by positivity
  -- π(m) L ≥ 0.69 m - L
  have pmL : 0.69 * (m : ℝ) - L ≤ (Nat.primeCounting m : ℝ) * L := by
    have : (Nat.primeCounting m : ℝ) * Real.log m ≤ (Nat.primeCounting m : ℝ) * L :=
      mul_le_mul_of_nonneg_left hlL hpm0
    nlinarith
  -- L is tiny compared with n
  have hLn : L ≤ (n : ℝ) / 1000 + 999 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n / 1000)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h1000 : Real.log 1000 ≤ 999 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)
      linarith
    rw [← hL] at h
    linarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hsmall : (n : ℝ) / L ^ 3 ≤ Real.log 2 * (Nat.primeCounting m : ℝ) := by
    rw [div_le_iff₀ hL3]
    have hL2 : (324 : ℝ) ≤ L ^ 2 := by nlinarith
    have hA : (0.69 * (m : ℝ) - L) * L ^ 2 ≤ (Nat.primeCounting m : ℝ) * L ^ 3 := by
      have := mul_le_mul_of_nonneg_right pmL (by positivity : (0 : ℝ) ≤ L ^ 2)
      nlinarith
    have hpos : (0.3 : ℝ) * n ≤ 0.69 * (m : ℝ) - L := by nlinarith
    have hB : (n : ℝ) ≤ 0.69 * ((0.69 * (m : ℝ) - L) * L ^ 2) := by nlinarith
    have hC : 0.69 * ((Nat.primeCounting m : ℝ) * L ^ 3) ≤
        Real.log 2 * ((Nat.primeCounting m : ℝ) * L ^ 3) :=
      mul_le_mul_of_nonneg_right hlog2 (by positivity)
    nlinarith
  rw [div_le_iff₀ hL0]
  linarith

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n < 90000000
  · exact h2 n hn h
  · exact large h1 n (by omega)

end OMA.R_OeisA7918_conjecture2_R2_H2_R1
