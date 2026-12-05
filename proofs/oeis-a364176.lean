import OMAStatements.S_oeis_a364176
import Mathlib

namespace OMA.P_oeis_a364176

open Nat

lemma hdiv (C X D q : ℕ) (h : C * D = 60) : C * X / q = 60 * X / q / D := by
  rw [Nat.div_div_eq_div_mul, show 60 * X = C * X * D by rw [← h]; ring,
    Nat.mul_div_mul_right _ _ (by cases D <;> simp_all [h])]

lemma split60 (X q : ℕ) : ∃ t r, r < 60 ∧ 60 * X / q = 60 * t + r := by
  refine ⟨(60 * X / q) / 60, (60 * X / q) % 60, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [Nat.div_add_mod (60 * X / q) 60]

lemma floor_even (m q : ℕ) :
    15 * m / q + 12 * m / q + 10 * m / q + 2 * m / q ≤ 30 * m / q + 5 * m / q + 4 * m / q := by
  have h2 := hdiv 2 m 30 q (by norm_num)
  have h4 := hdiv 4 m 15 q (by norm_num)
  have h5 := hdiv 5 m 12 q (by norm_num)
  have h10 := hdiv 10 m 6 q (by norm_num)
  have h12 := hdiv 12 m 5 q (by norm_num)
  have h15 := hdiv 15 m 4 q (by norm_num)
  have h30 := hdiv 30 m 2 q (by norm_num)
  rw [h2, h4, h5, h10, h12, h15, h30]
  obtain ⟨t, r, hr, hj⟩ := split60 m q
  rw [hj]
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    5 * N / Q + 12 * N / Q + 2 * N / Q ≤ 4 * N / Q + 15 * N / Q := by
  have h2 := hdiv 2 N 30 Q (by norm_num)
  have h4 := hdiv 4 N 15 Q (by norm_num)
  have h5 := hdiv 5 N 12 Q (by norm_num)
  have h12 := hdiv 12 N 5 Q (by norm_num)
  have h15 := hdiv 15 N 4 Q (by norm_num)
  rw [h2, h4, h5, h12, h15]
  obtain ⟨t, r, hr, hj⟩ := split60 N Q
  rw [hj]
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (5 * k + 2) / q + (12 * k + 6) / q + (2 * k + 1) / q ≤ (4 * k + 2) / q + (15 * k + 7) / q := by
  have h2 : (2 * k + 1) / q = 2 * (2 * k + 1) / (2 * q) := by
    rw [show 2 * (2 * k + 1) = 2 * (2 * k + 1) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h4 : (4 * k + 2) / q = 4 * (2 * k + 1) / (2 * q) := by
    rw [show 4 * (2 * k + 1) = 2 * (4 * k + 2) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h5 : (5 * k + 2) / q = 5 * (2 * k + 1) / (2 * q) := by
    rw [show 5 * (2 * k + 1) = 2 * (5 * k + 2) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h12 : (12 * k + 6) / q = 12 * (2 * k + 1) / (2 * q) := by
    rw [show 12 * (2 * k + 1) = 2 * (12 * k + 6) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h15 : (15 * k + 7) / q = 15 * (2 * k + 1) / (2 * q) := by
    rw [show 15 * (2 * k + 1) = 2 * (15 * k + 7) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  rw [h2, h4, h5, h12, h15]
  exact floor_gen (2 * k + 1) (2 * q)

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma dvd_even (m : ℕ) :
    (15 * m)! * (12 * m)! * (10 * m)! * (2 * m)! ∣ (30 * m)! * (5 * m)! * (4 * m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (30 * m + 1) hp (by omega),
      fact_val p _ (30 * m + 1) hp (by omega),
      fact_val p _ (30 * m + 1) hp (by omega),
      fact_val p _ (30 * m + 1) hp (by omega),
      fact_val p _ (30 * m + 1) hp (by omega),
      fact_val p _ (30 * m + 1) hp (by omega),
      fact_val p _ (30 * m + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (5 * k + 2)! * (12 * k + 6)! * (2 * k + 1)! ∣ (4 * k + 2)! * (15 * k + 7)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (15 * k + 8) hp (by omega),
      fact_val p _ (15 * k + 8) hp (by omega),
      fact_val p _ (15 * k + 8) hp (by omega),
      fact_val p _ (15 * k + 8) hp (by omega),
      fact_val p _ (15 * k + 8) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364176.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364176.a
  have e0 : (15 * ((2 * m : ℕ) : ℝ) + 1) = ((30 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (5 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((5 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (15 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((15 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (6 * ((2 * m : ℕ) : ℝ) + 1) = ((12 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e5 : (5 * ((2 * m : ℕ) : ℝ) + 1) = ((10 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e6 : (((2 * m : ℕ) : ℝ) + 1) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((30 * m)! * (5 * m)! * (4 * m)! : ℕ) : ℝ)) =
      ((((15 * m)! * (12 * m)! * (10 * m)! * (2 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364176.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (20 * k + 10) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364176.a
  have e0 : (15 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((30 * k + 15 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (5 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((5 * k + 2 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (15 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((15 * k + 7 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e4 : (6 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((12 * k + 6 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e5 : (5 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((10 * k + 5 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e6 : (((2 * k + 1 : ℕ) : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d5 : ((2 * (5 * k + 2) + 1 : ℕ)‼ : ℝ) =
      (((10 * k + 5)! : ℕ) : ℝ) / (2 ^ (5 * k + 2) * (((5 * k + 2)! : ℕ) : ℝ)) := by
    have h := odd_fact (5 * k + 2)
    have h2 : 2 * (5 * k + 2) + 1 = 10 * k + 5 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d15 : ((2 * (15 * k + 7) + 1 : ℕ)‼ : ℝ) =
      (((30 * k + 15)! : ℕ) : ℝ) / (2 ^ (15 * k + 7) * (((15 * k + 7)! : ℕ) : ℝ)) := by
    have h := odd_fact (15 * k + 7)
    have h2 : 2 * (15 * k + 7) + 1 = 30 * k + 15 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d5, d15]
  have hcr : (c : ℝ) = ((((4 * k + 2)! * (15 * k + 7)! : ℕ) : ℝ)) /
      ((((5 * k + 2)! * (12 * k + 6)! * (2 * k + 1)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a364176

theorem OMA.solution : type_of% @OMA.S_oeis_a364176.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364176.a_even m
  · exact OMA.P_oeis_a364176.a_odd m
