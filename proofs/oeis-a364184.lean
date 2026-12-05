import OMAStatements.S_oeis_a364184
import Mathlib

namespace OMA.P_oeis_a364184

open Nat

lemma floor_even (m q : ℕ) :
    12 * m / q + 9 * m / q + 8 * m / q + 2 * m / q ≤ 24 * m / q + 4 * m / q + 3 * m / q := by
  have h2 : 2 * m / q = 72 * m / q / 36 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 2 * m * 36 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h3 : 3 * m / q = 72 * m / q / 24 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 3 * m * 24 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h4 : 4 * m / q = 72 * m / q / 18 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 4 * m * 18 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h8 : 8 * m / q = 72 * m / q / 9 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 8 * m * 9 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h9 : 9 * m / q = 72 * m / q / 8 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 9 * m * 8 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h12 : 12 * m / q = 72 * m / q / 6 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 12 * m * 6 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h24 : 24 * m / q = 72 * m / q / 3 := by
    rw [Nat.div_div_eq_div_mul, show 72 * m = 24 * m * 3 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [h2, h3, h4, h8, h9, h12, h24]
  generalize 72 * m / q = j
  have hr : j % 72 < 72 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 72 * (j / 72) + j % 72 := (Nat.div_add_mod j 72).symm
  generalize j % 72 = r at *
  generalize j / 72 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    3 * N / Q + 12 * N / Q + 18 * N / Q + 8 * N / Q + 2 * N / Q ≤ 24 * N / Q + 4 * N / Q + 6 * N / Q + 9 * N / Q := by
  have h2 : 2 * N / Q = 72 * N / Q / 36 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 2 * N * 36 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h3 : 3 * N / Q = 72 * N / Q / 24 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 3 * N * 24 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h4 : 4 * N / Q = 72 * N / Q / 18 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 4 * N * 18 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h6 : 6 * N / Q = 72 * N / Q / 12 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 6 * N * 12 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h8 : 8 * N / Q = 72 * N / Q / 9 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 8 * N * 9 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h9 : 9 * N / Q = 72 * N / Q / 8 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 9 * N * 8 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h12 : 12 * N / Q = 72 * N / Q / 6 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 12 * N * 6 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h18 : 18 * N / Q = 72 * N / Q / 4 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 18 * N * 4 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h24 : 24 * N / Q = 72 * N / Q / 3 := by
    rw [Nat.div_div_eq_div_mul, show 72 * N = 24 * N * 3 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [h2, h3, h4, h6, h8, h9, h12, h18, h24]
  generalize 72 * N / Q = j
  have hr : j % 72 < 72 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 72 * (j / 72) + j % 72 := (Nat.div_add_mod j 72).symm
  generalize j % 72 = r at *
  generalize j / 72 = t at *
  subst hjd
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (3 * k + 1) / q + (12 * k + 6) / q + (18 * k + 9) / q + (8 * k + 4) / q + (2 * k + 1) / q ≤ (24 * k + 12) / q + (4 * k + 2) / q + (6 * k + 3) / q + (9 * k + 4) / q := by
  have h2 : (2 * k + 1) / q = 2 * (2 * k + 1) / (2 * q) := by
    rw [show 2 * (2 * k + 1) = 2 * (2 * k + 1) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h3 : (3 * k + 1) / q = 3 * (2 * k + 1) / (2 * q) := by
    rw [show 3 * (2 * k + 1) = 2 * (3 * k + 1) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h4 : (4 * k + 2) / q = 4 * (2 * k + 1) / (2 * q) := by
    rw [show 4 * (2 * k + 1) = 2 * (4 * k + 2) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h6 : (6 * k + 3) / q = 6 * (2 * k + 1) / (2 * q) := by
    rw [show 6 * (2 * k + 1) = 2 * (6 * k + 3) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h8 : (8 * k + 4) / q = 8 * (2 * k + 1) / (2 * q) := by
    rw [show 8 * (2 * k + 1) = 2 * (8 * k + 4) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h9 : (9 * k + 4) / q = 9 * (2 * k + 1) / (2 * q) := by
    rw [show 9 * (2 * k + 1) = 2 * (9 * k + 4) + 1 by ring, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have h12 : (12 * k + 6) / q = 12 * (2 * k + 1) / (2 * q) := by
    rw [show 12 * (2 * k + 1) = 2 * (12 * k + 6) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h18 : (18 * k + 9) / q = 18 * (2 * k + 1) / (2 * q) := by
    rw [show 18 * (2 * k + 1) = 2 * (18 * k + 9) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  have h24 : (24 * k + 12) / q = 24 * (2 * k + 1) / (2 * q) := by
    rw [show 24 * (2 * k + 1) = 2 * (24 * k + 12) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [h2, h3, h4, h6, h8, h9, h12, h18, h24]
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
    (12 * m)! * (9 * m)! * (8 * m)! * (2 * m)! ∣ (24 * m)! * (4 * m)! * (3 * m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega),
      fact_val p _ (24 * m + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (3 * k + 1)! * (12 * k + 6)! * (18 * k + 9)! * (8 * k + 4)! * (2 * k + 1)! ∣ (24 * k + 12)! * (4 * k + 2)! * (6 * k + 3)! * (9 * k + 4)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega),
      fact_val p _ (24 * k + 13) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364184.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364184.a
  have e0 : (12 * ((2 * m : ℕ) : ℝ) + 1) = ((24 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((3 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (6 * ((2 * m : ℕ) : ℝ) + 1) = ((12 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (9 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e5 : (4 * ((2 * m : ℕ) : ℝ) + 1) = ((8 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e6 : (((2 * m : ℕ) : ℝ) + 1) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((24 * m)! * (4 * m)! * (3 * m)! : ℕ) : ℝ)) =
      ((((12 * m)! * (9 * m)! * (8 * m)! * (2 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364184.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (12 * k + 6) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364184.a
  have e0 : (12 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((24 * k + 12 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e2 : (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((3 * k + 1 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e3 : (6 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((12 * k + 6 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (9 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((9 * k + 4 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e5 : (4 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((8 * k + 4 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e6 : (((2 * k + 1 : ℕ) : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d3 : ((2 * (3 * k + 1) + 1 : ℕ)‼ : ℝ) =
      (((6 * k + 3)! : ℕ) : ℝ) / (2 ^ (3 * k + 1) * (((3 * k + 1)! : ℕ) : ℝ)) := by
    have h := odd_fact (3 * k + 1)
    have h2 : 2 * (3 * k + 1) + 1 = 6 * k + 3 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d9 : ((2 * (9 * k + 4) + 1 : ℕ)‼ : ℝ) =
      (((18 * k + 9)! : ℕ) : ℝ) / (2 ^ (9 * k + 4) * (((9 * k + 4)! : ℕ) : ℝ)) := by
    have h := odd_fact (9 * k + 4)
    have h2 : 2 * (9 * k + 4) + 1 = 18 * k + 9 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d3, d9]
  have hcr : (c : ℝ) = ((((24 * k + 12)! * (4 * k + 2)! * (6 * k + 3)! * (9 * k + 4)! : ℕ) : ℝ)) /
      ((((3 * k + 1)! * (12 * k + 6)! * (18 * k + 9)! * (8 * k + 4)! * (2 * k + 1)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a364184

theorem OMA.solution : type_of% @OMA.S_oeis_a364184.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364184.a_even m
  · exact OMA.P_oeis_a364184.a_odd m
