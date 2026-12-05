import OMAStatements.S_oeis_a364180
import Mathlib

namespace OMA.P_oeis_a364180

open Nat

lemma hdiv (C X D q : ℕ) (h : C * D = 140) : C * X / q = 140 * X / q / D := by
  rw [Nat.div_div_eq_div_mul, show 140 * X = C * X * D by rw [← h]; ring,
    Nat.mul_div_mul_right _ _ (by cases D <;> simp_all [h])]

lemma hdiv1 (X q : ℕ) : X / q = 140 * X / q / 140 := by
  rw [Nat.div_div_eq_div_mul, show 140 * X = X * 140 by ring,
    Nat.mul_div_mul_right _ _ (by norm_num)]

lemma split140 (X q : ℕ) : ∃ t r, r < 140 ∧ 140 * X / q = 140 * t + r := by
  refine ⟨(140 * X / q) / 140, (140 * X / q) % 140, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [Nat.div_add_mod (140 * X / q) 140]

lemma floor_even (m q : ℕ) :
    10 * m / q + 7 * m / q + 4 * m / q ≤ 20 * m / q + m / q := by
  have h1 := hdiv1 m q
  have h4 := hdiv 4 m 35 q (by norm_num)
  have h7 := hdiv 7 m 20 q (by norm_num)
  have h10 := hdiv 10 m 14 q (by norm_num)
  have h20 := hdiv 20 m 7 q (by norm_num)
  rw [h1, h4, h7, h10, h20]
  obtain ⟨t, r, hr, hj⟩ := split140 m q
  rw [hj]
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    N / Q + 10 * N / Q + 14 * N / Q + 4 * N / Q ≤ 20 * N / Q + 2 * N / Q + 7 * N / Q := by
  have h1 := hdiv1 N Q
  have h2 := hdiv 2 N 70 Q (by norm_num)
  have h4 := hdiv 4 N 35 Q (by norm_num)
  have h7 := hdiv 7 N 20 Q (by norm_num)
  have h10 := hdiv 10 N 14 Q (by norm_num)
  have h14 := hdiv 14 N 10 Q (by norm_num)
  have h20 := hdiv 20 N 7 Q (by norm_num)
  rw [h1, h2, h4, h7, h10, h14, h20]
  obtain ⟨t, r, hr, hj⟩ := split140 N Q
  rw [hj]
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (k) / q + (10 * k + 5) / q + (14 * k + 7) / q + (4 * k + 2) / q ≤ (20 * k + 10) / q + (2 * k + 1) / q + (7 * k + 3) / q := by
  have h1 : (k) / q = (2 * k + 1) / (2 * q) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have h2 : (2 * k + 1) / q = 2 * (2 * k + 1) / (2 * q) := by
    rw [show 2 * (2 * k + 1) = 2 * (2 * k + 1) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h4 : (4 * k + 2) / q = 4 * (2 * k + 1) / (2 * q) := by
    rw [show 4 * (2 * k + 1) = 2 * (4 * k + 2) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h7 : (7 * k + 3) / q = 7 * (2 * k + 1) / (2 * q) := by
    rw [show 7 * (2 * k + 1) = 2 * (7 * k + 3) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h10 : (10 * k + 5) / q = 10 * (2 * k + 1) / (2 * q) := by
    rw [show 10 * (2 * k + 1) = 2 * (10 * k + 5) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h14 : (14 * k + 7) / q = 14 * (2 * k + 1) / (2 * q) := by
    rw [show 14 * (2 * k + 1) = 2 * (14 * k + 7) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h20 : (20 * k + 10) / q = 20 * (2 * k + 1) / (2 * q) := by
    rw [show 20 * (2 * k + 1) = 2 * (20 * k + 10) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [h1, h2, h4, h7, h10, h14, h20]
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
    (10 * m)! * (7 * m)! * (4 * m)! ∣ (20 * m)! * (m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (20 * m + 1) hp (by omega),
      fact_val p _ (20 * m + 1) hp (by omega),
      fact_val p _ (20 * m + 1) hp (by omega),
      fact_val p _ (20 * m + 1) hp (by omega),
      fact_val p _ (20 * m + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (k)! * (10 * k + 5)! * (14 * k + 7)! * (4 * k + 2)! ∣ (20 * k + 10)! * (2 * k + 1)! * (7 * k + 3)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (20 * k + 11) hp (by omega),
      fact_val p _ (20 * k + 11) hp (by omega),
      fact_val p _ (20 * k + 11) hp (by omega),
      fact_val p _ (20 * k + 11) hp (by omega),
      fact_val p _ (20 * k + 11) hp (by omega),
      fact_val p _ (20 * k + 11) hp (by omega),
      fact_val p _ (20 * k + 11) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364180.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364180.a
  have e0 : (10 * ((2 * m : ℕ) : ℝ) + 1) = ((20 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (5 * ((2 * m : ℕ) : ℝ) + 1) = ((10 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (7 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((7 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((20 * m)! * (m)! : ℕ) : ℝ)) =
      ((((10 * m)! * (7 * m)! * (4 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364180.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (12 * k + 6) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364180.a
  have e0 : (10 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((20 * k + 10 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (5 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((10 * k + 5 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (7 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((7 * k + 3 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e4 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d1 : ((2 * (k) + 1 : ℕ)‼ : ℝ) =
      (((2 * k + 1)! : ℕ) : ℝ) / (2 ^ (k) * (((k)! : ℕ) : ℝ)) := by
    have h := odd_fact (k)
    have h2 : 2 * (k) + 1 = 2 * k + 1 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d7 : ((2 * (7 * k + 3) + 1 : ℕ)‼ : ℝ) =
      (((14 * k + 7)! : ℕ) : ℝ) / (2 ^ (7 * k + 3) * (((7 * k + 3)! : ℕ) : ℝ)) := by
    have h := odd_fact (7 * k + 3)
    have h2 : 2 * (7 * k + 3) + 1 = 14 * k + 7 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d1, d7]
  have hcr : (c : ℝ) = ((((20 * k + 10)! * (2 * k + 1)! * (7 * k + 3)! : ℕ) : ℝ)) /
      ((((k)! * (10 * k + 5)! * (14 * k + 7)! * (4 * k + 2)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a364180

theorem OMA.solution : type_of% @OMA.S_oeis_a364180.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364180.a_even m
  · exact OMA.P_oeis_a364180.a_odd m
