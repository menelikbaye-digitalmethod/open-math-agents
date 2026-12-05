import OMAStatements.S_oeis_a364173
import Mathlib

namespace OMA.P_oeis_a364173

open Nat

lemma floor_even (m q : ℕ) (hq : 0 < q) :
    9 * m / q + 8 * m / q + 6 * m / q + 2 * m / q ≤ 18 * m / q + 4 * m / q + 3 * m / q := by
  have h9 : 9 * m / q = 18 * m / q / 2 := by
    rw [Nat.div_div_eq_div_mul, show 18 * m = 9 * m * 2 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h6 : 6 * m / q = 18 * m / q / 3 := by
    rw [Nat.div_div_eq_div_mul, show 18 * m = 6 * m * 3 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h2 : 2 * m / q = 18 * m / q / 9 := by
    rw [Nat.div_div_eq_div_mul, show 18 * m = 2 * m * 9 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h3 : 3 * m / q = 18 * m / q / 6 := by
    rw [Nat.div_div_eq_div_mul, show 18 * m = 3 * m * 6 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h4 : 4 * m / q = 8 * m / q / 2 := by
    rw [Nat.div_div_eq_div_mul, show 8 * m = 4 * m * 2 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [h9, h6, h2, h3, h4]
  have hj1 : q * (18 * m / q) ≤ 18 * m := Nat.mul_div_le _ _
  have hj2 : 18 * m < q * (18 * m / q + 1) := Nat.lt_mul_div_succ _ hq
  have hi1 : q * (8 * m / q) ≤ 8 * m := Nat.mul_div_le _ _
  have hi2 : 8 * m < q * (8 * m / q + 1) := Nat.lt_mul_div_succ _ hq
  generalize 18 * m / q = j at *
  generalize 8 * m / q = i at *
  have e1 : 4 * j < 9 * (i + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    have a1 : q * (4 * j) = 4 * (q * j) := by ring
    have a2 : q * (9 * (i + 1)) = 9 * (q * (i + 1)) := by ring
    rw [a1, a2]; linarith
  have e2 : 9 * i < 4 * (j + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    have a1 : q * (9 * i) = 9 * (q * i) := by ring
    have a2 : q * (4 * (j + 1)) = 4 * (q * (j + 1)) := by ring
    rw [a1, a2]; linarith
  have hr : j % 18 < 18 := Nat.mod_lt _ (by norm_num)
  have hjd : j = 18 * (j / 18) + j % 18 := (Nat.div_add_mod j 18).symm
  generalize j % 18 = r at *
  generalize j / 18 = t at *
  subst hjd
  clear hj1 hj2 hi1 hi2
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) (hq : 0 < q) :
    (8 * k + 4) / q + (2 * k + 1) / q + (3 * k + 1) / q ≤ (4 * k + 2) / q + (9 * k + 4) / q := by
  have h4 : (4 * k + 2) / q = (8 * k + 4) / q / 2 := by
    rw [Nat.div_div_eq_div_mul, show 8 * k + 4 = (4 * k + 2) * 2 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h2 : (2 * k + 1) / q = (8 * k + 4) / q / 4 := by
    rw [Nat.div_div_eq_div_mul, show 8 * k + 4 = (2 * k + 1) * 4 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  have h3 : (3 * k + 1) / q ≤ (9 * k + 4) / q / 3 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_right (3 * k + 1) q (show 0 < 3 by norm_num)]
    exact Nat.div_le_div_right (by omega)
  rw [h4, h2]
  have hj1 : q * ((9 * k + 4) / q) ≤ 9 * k + 4 := Nat.mul_div_le _ _
  have hj2 : 9 * k + 4 < q * ((9 * k + 4) / q + 1) := Nat.lt_mul_div_succ _ hq
  have hi1 : q * ((8 * k + 4) / q) ≤ 8 * k + 4 := Nat.mul_div_le _ _
  have hi2 : 8 * k + 4 < q * ((8 * k + 4) / q + 1) := Nat.lt_mul_div_succ _ hq
  generalize (9 * k + 4) / q = j at *
  generalize (8 * k + 4) / q = i at *
  have e1 : 8 * j < 9 * (i + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    have a1 : q * (8 * j) = 8 * (q * j) := by ring
    have a2 : q * (9 * (i + 1)) = 9 * (q * (i + 1)) := by ring
    rw [a1, a2]; linarith
  have e2 : 9 * i < 8 * (j + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    have a1 : q * (9 * i) = 9 * (q * i) := by ring
    have a2 : q * (8 * (j + 1)) = 8 * (q * (j + 1)) := by ring
    rw [a1, a2]
    have : 9 * k + 5 ≤ q * (j + 1) := hj2
    linarith
  have hr : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hid : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  generalize i % 8 = r at *
  generalize i / 8 = t at *
  subst hid
  clear hj1 hj2 hi1 hi2
  interval_cases r <;> omega

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma dvd_even (m : ℕ) :
    (9 * m)! * (8 * m)! * (6 * m)! * (2 * m)! ∣ (18 * m)! * (4 * m)! * (3 * m)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (mul_ne_zero (f _) (f _)) (f _)) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _), fmul _ _ p (f _) (f _),
      fmul _ _ p (mul_ne_zero (f _) (f _)) (f _), fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (18 * m + 1) hp (by omega), fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega), fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega), fact_val p _ (18 * m + 1) hp (by omega),
      fact_val p _ (18 * m + 1) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i) (pow_pos hp.pos _))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (8 * k + 4)! * (2 * k + 1)! * (3 * k + 1)! ∣ (4 * k + 2)! * (9 * k + 4)! := by
  have f := Nat.factorial_ne_zero
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · rw [fmul _ _ p (mul_ne_zero (f _) (f _)) (f _), fmul _ _ p (f _) (f _),
      fmul _ _ p (f _) (f _)]
    rw [fact_val p _ (9 * k + 5) hp (by omega), fact_val p _ (9 * k + 5) hp (by omega),
      fact_val p _ (9 * k + 5) hp (by omega), fact_val p _ (9 * k + 5) hp (by omega),
      fact_val p _ (9 * k + 5) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i) (pow_pos hp.pos _))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364173.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364173.a
  have e1 : (9 * ((2 * m : ℕ) : ℝ) + 1) = ((18 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (3 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((3 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (9 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e5 : (4 * ((2 * m : ℕ) : ℝ) + 1) = ((8 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e6 : (3 * ((2 * m : ℕ) : ℝ) + 1) = ((6 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  simp only [Real.Gamma_nat_eq_factorial]
  rw [div_eq_iff (by positivity)]
  have hc' : (((18 * m)! * (4 * m)! * (3 * m)! : ℕ) : ℝ) =
      (((9 * m)! * (8 * m)! * (6 * m)! * (2 * m)! * c : ℕ) : ℝ) := by rw [hc]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364173.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (12 * k + 6) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364173.a
  have e1 : (9 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((18 * k + 9 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((3 * k + 1 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e4 : (9 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((9 * k + 4 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e5 : (4 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((8 * k + 4 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e6 : (3 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((6 * k + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e1, e2, e3, e4, e5, e6, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have g1 : (18 * k + 9)! = (2 * (9 * k + 4) + 1)‼ * (2 ^ (9 * k + 4) * (9 * k + 4)!) := by
    rw [← odd_fact]; congr 1; ring
  have g2 : (6 * k + 3)! = (2 * (3 * k + 1) + 1)‼ * (2 ^ (3 * k + 1) * (3 * k + 1)!) := by
    rw [← odd_fact]; congr 1; ring
  rw [g1, g2]
  have hc' : (((4 * k + 2)! * (9 * k + 4)! : ℕ) : ℝ) =
      (((8 * k + 4)! * (2 * k + 1)! * (3 * k + 1)! * c : ℕ) : ℝ) := by rw [hc]
  have hA : ((2 * (9 * k + 4) + 1 : ℕ)‼ : ℝ) ≠ 0 := by positivity
  have hB : ((2 * (3 * k + 1) + 1 : ℕ)‼ : ℝ) ≠ 0 := by positivity
  have hs : √Real.pi ≠ 0 := by positivity
  have h1 : (((8 * k + 4)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (((2 * k + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : (((3 * k + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hc' ⊢
  rw [div_eq_iff (by positivity)]
  field_simp
  have : (2 : ℝ) ^ (9 * k + 4) * 2 ^ (9 * k + 4 + 1) =
      2 ^ (12 * k + 6) * (2 ^ (3 * k + 1 + 1) * 2 ^ (3 * k + 1)) := by ring
  linear_combination (2 : ℝ) ^ (9 * k + 4) * 2 ^ (9 * k + 4 + 1) * hc'

end OMA.P_oeis_a364173

theorem OMA.solution : type_of% @OMA.S_oeis_a364173.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364173.a_even m
  · exact OMA.P_oeis_a364173.a_odd m
