import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1

/-!
Proof of `OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1`.
Let X = 16 (s + 1) 2^s. Chebyshev's bounds in Mathlib give
X log 2 - log (X + 1) <= psi X <= pi(X) log X. With log X <= 4 log 2 + s + s log 2 and
log (X + 1) <= log 2 + log X, the assumption pi(X) <= 2^s would contradict log 2 > 0.69.
Hence more than 2^s primes are at most X, so the prime of index 2^s is at most X.
-/

namespace OMAProof.Erdos358H1

open Real

lemma key (s : ℕ) : (2 ^ s : ℝ) < Nat.primeCounting (16 * (s + 1) * 2 ^ s) := by
  set X : ℕ := 16 * (s + 1) * 2 ^ s with hX
  have hL : (0.69 : ℝ) < log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h2s : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hXr : (X : ℝ) = 16 * ((s : ℝ) + 1) * 2 ^ s := by
    rw [hX]
    push_cast
    ring
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXr]
    nlinarith
  have hlogX : log (X : ℝ) = 4 * log 2 + log ((s : ℝ) + 1) + s * log 2 := by
    rw [hXr, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    ring
  have hlogs : log ((s : ℝ) + 1) ≤ s := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < s + 1 by positivity)
    linarith
  have hlogs0 : 0 ≤ log ((s : ℝ) + 1) := log_nonneg (by linarith)
  have hlogX1 : log ((X : ℝ) + 1) ≤ log 2 + log X := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  have hpsi1 := Chebyshev.psi_ge X
  have hpsi2 := Chebyshev.psi_le_primeCounting_mul_log X
  have hlogpos : 0 < log (X : ℝ) := by
    rw [hlogX]
    nlinarith
  by_contra hcon
  push Not at hcon
  have h3 : (Nat.primeCounting X : ℝ) * log X ≤ 2 ^ s * log X :=
    mul_le_mul_of_nonneg_right hcon hlogpos.le
  have hB : log (X : ℝ) ≤ 4 * log 2 + s + s * log 2 := by
    rw [hlogX]
    linarith
  have h4 : (2 : ℝ) ^ s * log X ≤ 2 ^ s * (4 * log 2 + s + s * log 2) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h5 : (X : ℝ) * log 2 - (log 2 + (4 * log 2 + s + s * log 2)) ≤
      2 ^ s * (4 * log 2 + s + s * log 2) := by
    linarith
  rw [hXr] at h5
  have hbr : 0 ≤ 12 * log 2 + 15 * s * log 2 - s := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h2s) hbr]

end OMAProof.Erdos358H1

open OMAProof.Erdos358H1 in
theorem OMA.solution :
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R1.H1 := by
  intro s
  have h : 2 ^ s < Nat.primeCounting (16 * (s + 1) * 2 ^ s) := by
    exact_mod_cast key s
  have h2 : Nat.nth Nat.Prime (2 ^ s) < 16 * (s + 1) * 2 ^ s + 1 :=
    Nat.nth_lt_of_lt_count h
  omega
