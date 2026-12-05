import OMAStatements.S_mse_3563821
import Mathlib

open OMA.S_mse_3563821

open scoped ArithmeticFunction.sigma in
theorem OMA.sig_mul_ge3563821 (d c : ℕ) (hc : 0 < c) (hd : 0 < d) :
    c * σ 1 d ≤ σ 1 (d * c) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  calc ∑ e ∈ d.divisors, c * e = ∑ e ∈ d.divisors.image (fun e => e * c), e := by
        rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hc h)]
        exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    _ ≤ ∑ e ∈ (d * c).divisors, e := Finset.sum_le_sum_of_subset (by
        intro x hx
        simp only [Finset.mem_image, Nat.mem_divisors] at hx ⊢
        obtain ⟨e, ⟨he, -⟩, rfl⟩ := hx
        exact ⟨Nat.mul_dvd_mul_right he c, by positivity⟩)

open scoped ArithmeticFunction.sigma in
theorem OMA.not_perf3563821 (D n : ℕ) (hn : 0 < n) (hD : D ∣ n) (hab : 2 * D < σ 1 D) :
    σ 1 n ≠ 2 * n := by
  obtain ⟨c, rfl⟩ := hD
  have hc : 0 < c := Nat.pos_of_mul_pos_left hn
  have hd : 0 < D := Nat.pos_of_mul_pos_right hn
  have := OMA.sig_mul_ge3563821 D c hc hd
  intro h
  rw [h] at this
  have : c * σ 1 D ≤ c * (2 * D) := by linarith
  have := Nat.le_of_mul_le_mul_left this hc
  omega

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_mse_3563821.main := by
  intro p k m hp hp4 hm hperf h105
  have hn : 0 < p ^ k * m ^ 2 := by have := hp.pos; positivity
  have hm_of (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) (hd : q ∣ p ^ k * m ^ 2) : q ∣ m := by
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
    · exact hq.dvd_of_dvd_pow h
  have h3 : 3 ∣ m := hm_of 3 (by norm_num) (by omega) (dvd_trans (by norm_num) h105)
  have h7 : 7 ∣ m := hm_of 7 (by norm_num) (by omega) (dvd_trans (by norm_num) h105)
  have h21 : 21 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h7
  have hmul : ∀ {a b : ℕ}, a.Coprime b → σ 1 (a * b) = σ 1 a * σ 1 b := fun h =>
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  by_cases h5m : 5 ∣ m
  · have h105m : 105 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h21 h5m
    have hD : 11025 ∣ p ^ k * m ^ 2 :=
      dvd_mul_of_dvd_left (by simpa using pow_dvd_pow_of_dvd h105m 2) _ |>.trans (by
        rw [mul_comm])
    have e : σ 1 11025 = 22971 := by
      rw [show (11025 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 2 by norm_num, hmul (by norm_num),
        hmul (by norm_num),
        ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3),
        ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5),
        ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
      simp [Finset.sum_range_succ]
    exact OMA.not_perf3563821 11025 _ hn hD (by rw [e]; norm_num) hperf
  · have h5 : 5 ∣ p ^ k * m ^ 2 := dvd_trans (by norm_num) h105
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with h | h
    · have hp5 : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
        ((Nat.prime_five).dvd_of_dvd_pow h)
      have h441 : 441 ∣ m ^ 2 := by simpa using pow_dvd_pow_of_dvd h21 2
      have hD : 2205 ∣ p ^ k * m ^ 2 := by
        rw [show (2205 : ℕ) = 5 * 441 by norm_num]
        exact mul_dvd_mul h h441
      have e : σ 1 2205 = 4446 := by
        rw [show (2205 : ℕ) = 5 ^ 1 * 3 ^ 2 * 7 ^ 2 by norm_num, hmul (by norm_num),
          hmul (by norm_num),
          ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3),
          ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5),
          ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
        simp [Finset.sum_range_succ]
      exact OMA.not_perf3563821 2205 _ hn hD (by rw [e]; norm_num) hperf
    · exact absurd ((Nat.prime_five).dvd_of_dvd_pow h) h5m
