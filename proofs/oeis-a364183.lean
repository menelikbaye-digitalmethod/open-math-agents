import OMAStatements.S_oeis_a364183
import Mathlib

open Nat

lemma fl (m q : ℕ) : 12*m/q + 8*m/q + 7*m/q + 2*m/q ≤ 24*m/q + 4*m/q + m/q ∧
    m/q + 12*m/q + 8*m/q + 14*m/q ≤ 24*m/q + 4*m/q + 7*m/q := by
  have e (c d) (h : c * d = 168 := by norm_num) : c * m / q = 168 * m / q / d := by
    rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm, Nat.mul_div_mul_right _ _ (pos_of_ne_zero (by rintro rfl; simp at h))]
  rw [e 12 14, e 8 21, e 7 24, e 2 84, e 24 7, e 4 42, e 14 12, show m / q = _ by simpa using e 1 168]
  generalize 168 * m / q = j
  obtain ⟨r, t, hr, rfl⟩ : ∃ r t, r < 168 ∧ j = r + 168 * t := ⟨_, _, mod_lt _ (by norm_num), (mod_add_div _ _).symm⟩
  interval_cases r <;> omega

lemma dv {a b c d e f g : ℕ} (h : ∀ q, a/q + b/q + c/q + d/q ≤ e/q + f/q + g/q) : a ! * b ! * c ! * d ! ∣ e ! * f ! * g ! := by
  rw [← factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have := Fact.mk hp
    have k (n) (hn : n < a + b + c + d + e + f + g + 1) : (n !).factorization p = ∑ i ∈ Finset.Ico 1 (a + b + c + d + e + f + g + 1), n / p ^ i := by
      rw [factorization_def _ hp, padicValNat_factorial ((log_le_self _ _).trans_lt hn)]
    simp (disch := first | positivity | omega) only [Nat.factorization_mul, Finsupp.add_apply, k, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h _
  · simp [factorization_eq_zero_of_not_prime _ hp]

theorem OMA.solution : type_of% @OMA.S_oeis_a364183.main := by
  intro n
  have G (k : ℕ) {x : ℝ} (h : x = k) : Real.Gamma (x + 1) = k ! := by rw [h, Real.Gamma_nat_eq_factorial]
  have H (k : ℕ) {x : ℝ} (h : x = k + 1 / 2) : Real.Gamma (x + 1) = (2 * k + 1)! * √Real.pi / (2 ^ (2 * k + 1) * k !) := by
    rw [h, add_right_comm, Real.Gamma_nat_add_one_add_half, factorial_eq_mul_doubleFactorial, doubleFactorial_two_mul]
    push_cast; field_simp; ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨c, hc⟩ := dv fun q => (fl m q).1
    use c
    rw [OMA.S_oeis_a364183.a, G (24 * m), G (4 * m), G m, G (12 * m), G (8 * m), G (7 * m), G (2 * m), div_eq_iff (by positivity)]
    · exact_mod_cast hc.trans (mul_comm _ _)
    all_goals push_cast; ring
  · obtain ⟨c, hc⟩ := @dv m (12 * m + 6) (8 * m + 4) (14 * m + 7) (24 * m + 12) (4 * m + 2) (7 * m + 3) fun q => by
      have := (fl (2 * m + 1) (2 * q)).2; simp only [← Nat.div_div_eq_div_mul] at this; convert this using 5 <;> omega
    use 2 ^ (12 * m + 6) * c
    rw [OMA.S_oeis_a364183.a, G (24 * m + 12), G (4 * m + 2), H m, G (12 * m + 6), G (8 * m + 4), H (7 * m + 3), G (2 * m + 1), div_eq_iff (by positivity)]
    · have := congr_arg (Nat.cast (R := ℝ)) hc; push_cast at this ⊢; field_simp
      linear_combination (norm := ring_nf) 2 ^ (14 * m + 7) * this
    all_goals push_cast; ring
