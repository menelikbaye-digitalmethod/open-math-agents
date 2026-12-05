import OMAStatements.S_mo_393932
import Mathlib

/-!
Disproof of the conjecture of MathOverflow question 393932, for `k = 2` and `ε = 1`.

Put `X c = ∑ j, 2 ^ (-(c * 16 ^ j))`, so `x₁ = X 1 = ∑_{m even} 2 ^ (-4 ^ m)` and
`x₂ = X 4 = ∑_{m odd} 2 ^ (-4 ^ m)`. For `2 ^ (4 ^ m) ≤ N < 2 ^ (4 ^ (m + 1))` the coefficient
`2 ^ (4 ^ m)` in front of the `x_i` that contains the term `2 ^ (-4 ^ m)` leaves an error of
size about `2 ^ (-15 * 4 ^ m) < N ^ (-3)`. On the other hand `1, x₁, x₂` are linearly
independent over `ℚ`: multiplying an integer relation by `2 ^ (16 ^ J)` leaves a tiny real
number that must be an integer, and comparing the two tails forces the coefficients to vanish.
-/

namespace OMA.P_mo_393932

/-- The terms of the sparse series. -/
noncomputable def f (c j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (c * 16 ^ j)

/-- `X c = ∑ j, (1/2) ^ (c * 16 ^ j)`. -/
noncomputable def X (c : ℕ) : ℝ := ∑' j, f c j

lemma expo (c j K : ℕ) (hc : 1 ≤ c) : c * 16 ^ K + j ≤ c * 16 ^ (j + K) := by
  have h1 : j < 16 ^ j := Nat.lt_pow_self (by norm_num)
  have h2 : 1 ≤ c * 16 ^ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc c * 16 ^ K + j ≤ c * 16 ^ K * (j + 1) := by nlinarith
    _ ≤ c * 16 ^ K * 16 ^ j := Nat.mul_le_mul_left _ h1
    _ = c * 16 ^ (j + K) := by ring

lemma f_pos (c j : ℕ) : 0 < f c j := by unfold f; positivity

lemma f_le (c j K : ℕ) (hc : 1 ≤ c) : f c (j + K) ≤ f c K * (1 / 2) ^ j := by
  unfold f
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (expo c j K hc)

lemma tail_summable (c K : ℕ) (hc : 1 ≤ c) : Summable (fun j => f c (j + K)) :=
  Summable.of_nonneg_of_le (fun _ => (f_pos c _).le) (fun j => f_le c j K hc)
    (summable_geometric_two.mul_left _)

lemma tail_le (c K : ℕ) (hc : 1 ≤ c) : ∑' j, f c (j + K) ≤ 2 * f c K := by
  calc ∑' j, f c (j + K) ≤ ∑' j, f c K * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum (fun j => f_le c j K hc) (tail_summable c K hc)
          (summable_geometric_two.mul_left _)
    _ = 2 * f c K := by rw [tsum_mul_left, tsum_geometric_two]; ring

lemma le_tail (c K : ℕ) (hc : 1 ≤ c) : f c K ≤ ∑' j, f c (j + K) := by
  have := (tail_summable c K hc).le_tsum 0 (fun j _ => (f_pos c _).le)
  simpa using this

lemma split (c K : ℕ) (hc : 1 ≤ c) :
    X c = ∑ j ∈ Finset.range K, f c j + ∑' j, f c (j + K) := by
  have hs : Summable (f c) := by simpa using tail_summable c 0 hc
  exact (hs.sum_add_tsum_nat_add K).symm

lemma integral (c K n : ℕ) (h : ∀ j < K, c * 16 ^ j ≤ n) :
    (2 : ℝ) ^ n * ∑ j ∈ Finset.range K, f c j
      = ((∑ j ∈ Finset.range K, 2 ^ (n - c * 16 ^ j) : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := h j (Finset.mem_range.mp hj)
  unfold f
  conv_lhs => rw [← Nat.sub_add_cancel hj', pow_add]
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- `2 ^ n * X c` is an integer plus a tail `t` with `2 ^ n f c K ≤ t ≤ 2 * 2 ^ n * f c K`. -/
lemma approx (c K n : ℕ) (hc : 1 ≤ c) (h : ∀ j < K, c * 16 ^ j ≤ n) :
    ∃ I : ℕ, ∃ t : ℝ, (2 : ℝ) ^ n * X c = I + t ∧
      (2 : ℝ) ^ n * f c K ≤ t ∧ t ≤ 2 * (2 : ℝ) ^ n * f c K := by
  refine ⟨∑ j ∈ Finset.range K, 2 ^ (n - c * 16 ^ j),
    (2 : ℝ) ^ n * ∑' j, f c (j + K), ?_, ?_, ?_⟩
  · rw [split c K hc, mul_add, integral c K n h]
  · exact mul_le_mul_of_nonneg_left (le_tail c K hc) (by positivity)
  · have := mul_le_mul_of_nonneg_left (tail_le c K hc) (by positivity : (0 : ℝ) ≤ 2 ^ n)
    linarith

lemma f_succ (c J : ℕ) : f c (J + 1) = 1 / ((2 : ℝ) ^ (c * 16 ^ J)) ^ 16 := by
  unfold f
  rw [pow_succ, ← mul_assoc, pow_mul, one_div_pow, one_div_pow]

lemma f_four (J : ℕ) : f 4 J = 1 / ((2 : ℝ) ^ (16 ^ J)) ^ 4 := by
  unfold f
  rw [mul_comm, pow_mul, one_div_pow, one_div_pow]

/-- The final numeric estimate of the approximation part. -/
lemma fin_bound (y N t : ℝ) (hy : 2 ≤ y) (hN : 0 < N) (hNy : N < y ^ 4)
    (ht : t ≤ 2 * y * (1 / y ^ 16)) : t < 1 / N ^ 3 := by
  have hy0 : 0 < y := by linarith
  have h3 : N ^ 3 < y ^ 12 := by
    calc N ^ 3 < (y ^ 4) ^ 3 := pow_lt_pow_left₀ hNy hN.le (by norm_num)
      _ = y ^ 12 := by ring
  have hc : (2 : ℝ) ≤ y ^ 3 := le_trans hy (le_self_pow₀ (by linarith) (by norm_num))
  have h1 : 2 * y * (1 / y ^ 16) ≤ 1 / y ^ 12 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : y ^ 13 * 2 ≤ y ^ 13 * y ^ 3 := mul_le_mul_of_nonneg_left hc (by positivity)
    calc 2 * y * y ^ 12 = y ^ 13 * 2 := by ring
      _ ≤ y ^ 13 * y ^ 3 := this
      _ = 1 * y ^ 16 := by ring
  have h2 : 1 / y ^ 12 < 1 / N ^ 3 := one_div_lt_one_div_of_lt (by positivity) h3
  linarith

lemma approx_main (c J : ℕ) (hc : 1 ≤ c) (N : ℝ) (hlow : (2 : ℝ) ^ (c * 16 ^ J) ≤ N)
    (hup : N < ((2 : ℝ) ^ (c * 16 ^ J)) ^ 4) :
    ∃ I : ℕ, ∃ t : ℝ, (2 : ℝ) ^ (c * 16 ^ J) * X c = I + t ∧ 0 < t ∧ t < 1 / N ^ 3 := by
  obtain ⟨I, t, h1, h2, h3⟩ := approx c (J + 1) (c * 16 ^ J) hc (fun _ hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine ⟨I, t, h1, lt_of_lt_of_le (mul_pos (by positivity) (f_pos _ _)) h2, ?_⟩
  have hy : (2 : ℝ) ≤ 2 ^ (c * 16 ^ J) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (c * 16 ^ J) :=
        pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [f_succ] at h3
  exact fin_bound _ N t hy (by linarith) hup h3

/-- The non-degeneracy: an integer relation `c₀ + c₁ X 1 + c₂ X 4 = 0` is trivial. -/
lemma core (c0 c1 c2 : ℤ) (h : (c0 : ℝ) + c1 * X 1 + c2 * X 4 = 0) : c1 = 0 ∧ c2 = 0 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (|(c1 : ℝ)| + |(c2 : ℝ)| + 1))
  set y : ℝ := (2 : ℝ) ^ (16 ^ J) with hy_def
  have hJy : (J : ℝ) < y := by
    have a1 : J < 16 ^ J := Nat.lt_pow_self (by norm_num)
    have a2 : 16 ^ J < 2 ^ (16 ^ J) := Nat.lt_two_pow_self
    have : J < 2 ^ (16 ^ J) := a1.trans a2
    rw [hy_def]
    exact_mod_cast this
  have hy1 : (1 : ℝ) ≤ y := by rw [hy_def]; exact one_le_pow₀ (by norm_num)
  have hy0 : 0 < y := by linarith
  have hyC : 2 * (|(c1 : ℝ)| + |(c2 : ℝ)| + 1) < y := hJ.trans hJy
  obtain ⟨I1, t1, e1, l1, u1⟩ := approx 1 (J + 1) (16 ^ J) le_rfl (fun j hj => by
    rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨I4, t4, e4, l4, u4⟩ := approx 4 J (16 ^ J) (by norm_num) (fun j hj => by
    calc 4 * 16 ^ j ≤ 16 ^ (j + 1) := by rw [pow_succ]; omega
      _ ≤ 16 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [f_succ, one_mul] at l1 u1
  rw [f_four] at l4 u4
  rw [← hy_def] at e1 e4 l1 u1 l4 u4
  -- the tails are tiny
  have ut1 : t1 ≤ 2 / y ^ 3 := by
    have : 2 * y * (1 / y ^ 16) = 2 / y ^ 15 := by field_simp
    rw [this] at u1
    exact u1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hy1 (by norm_num)))
  have ut4 : t4 ≤ 2 / y ^ 3 := by
    have : 2 * y * (1 / y ^ 4) = 2 / y ^ 3 := by field_simp
    linarith
  have pt1 : 0 < t1 := lt_of_lt_of_le (by positivity) l1
  have pt4 : 0 < t4 := lt_of_lt_of_le (by positivity) l4
  -- the combination of the tails is an integer
  have hE : (c1 : ℝ) * t1 + c2 * t4 = ((-(c0 * 2 ^ (16 ^ J) + c1 * I1 + c2 * I4) : ℤ) : ℝ) := by
    push_cast
    have := congrArg (fun z => y * z) h
    simp only [mul_zero] at this
    linear_combination this - (c1 : ℝ) * e1 - (c2 : ℝ) * e4
  have y3 : y ≤ y ^ 3 := le_self_pow₀ hy1 (by norm_num)
  have hsmall : |(c1 : ℝ) * t1 + c2 * t4| < 1 := by
    have b1 : |(c1 : ℝ) * t1| ≤ |(c1 : ℝ)| * (2 / y ^ 3) := by
      rw [abs_mul, abs_of_pos pt1]; exact mul_le_mul_of_nonneg_left ut1 (abs_nonneg _)
    have b2 : |(c2 : ℝ) * t4| ≤ |(c2 : ℝ)| * (2 / y ^ 3) := by
      rw [abs_mul, abs_of_pos pt4]; exact mul_le_mul_of_nonneg_left ut4 (abs_nonneg _)
    have b3 : (|(c1 : ℝ)| + |(c2 : ℝ)|) * (2 / y ^ 3) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      linarith
    calc |(c1 : ℝ) * t1 + c2 * t4| ≤ |(c1 : ℝ) * t1| + |(c2 : ℝ) * t4| := abs_add_le _ _
      _ < 1 := by nlinarith
  have hzero : (c1 : ℝ) * t1 + c2 * t4 = 0 := by
    rw [hE] at hsmall ⊢
    have : |(-(c0 * 2 ^ (16 ^ J) + c1 * I1 + c2 * I4) : ℤ)| < 1 := by
      rw [← Int.cast_abs] at hsmall; exact_mod_cast hsmall
    have : (-(c0 * 2 ^ (16 ^ J) + c1 * I1 + c2 * I4) : ℤ) = 0 := by
      rw [abs_lt] at this; omega
    rw [this]; simp
  have hc2 : c2 = 0 := by
    by_contra hne
    have hc2a : (1 : ℝ) ≤ |(c2 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have heq : |(c2 : ℝ)| * t4 = |(c1 : ℝ)| * t1 := by
      have : (c2 : ℝ) * t4 = -((c1 : ℝ) * t1) := by linarith
      have := congrArg abs this
      rwa [abs_neg, abs_mul, abs_mul, abs_of_pos pt1, abs_of_pos pt4] at this
    have lo : y * (1 / y ^ 4) ≤ |(c2 : ℝ)| * t4 := by nlinarith
    have hi : |(c1 : ℝ)| * t1 ≤ |(c1 : ℝ)| * (2 * y * (1 / y ^ 16)) :=
      mul_le_mul_of_nonneg_left u1 (abs_nonneg _)
    have : y * (1 / y ^ 4) ≤ |(c1 : ℝ)| * (2 * y * (1 / y ^ 16)) := by linarith
    have key : y ^ 12 ≤ 2 * |(c1 : ℝ)| := by
      have e : y * (1 / y ^ 4) = (y ^ 12 * y) * (1 / y ^ 16) := by field_simp
      have e' : |(c1 : ℝ)| * (2 * y * (1 / y ^ 16)) = (2 * |(c1 : ℝ)| * y) * (1 / y ^ 16) := by
        ring
      rw [e, e'] at this
      have := le_of_mul_le_mul_right this (by positivity)
      exact le_of_mul_le_mul_right this hy0
    have : y ≤ y ^ 12 := le_self_pow₀ hy1 (by norm_num)
    have : 0 ≤ |(c2 : ℝ)| := abs_nonneg _
    linarith
  refine ⟨?_, hc2⟩
  rw [hc2] at hzero
  simp only [Int.cast_zero, zero_mul, add_zero] at hzero
  rcases mul_eq_zero.mp hzero with h' | h'
  · exact_mod_cast h'
  · exact absurd h' pt1.ne'

lemma indep : LinearIndependent ℚ ![(1 : ℝ), X 1, X 4] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Rat.smul_def, mul_one] at hg
  have e0 : ((g 0 : ℚ) : ℝ) * (g 0).den = (g 0).num := by exact_mod_cast Rat.mul_den_eq_num (g 0)
  have e1 : ((g 1 : ℚ) : ℝ) * (g 1).den = (g 1).num := by exact_mod_cast Rat.mul_den_eq_num (g 1)
  have e2 : ((g 2 : ℚ) : ℝ) * (g 2).den = (g 2).num := by exact_mod_cast Rat.mul_den_eq_num (g 2)
  have hrel : (((g 0).num * (g 1).den * (g 2).den : ℤ) : ℝ)
      + (((g 1).num * (g 0).den * (g 2).den : ℤ) : ℝ) * X 1
      + (((g 2).num * (g 0).den * (g 1).den : ℤ) : ℝ) * X 4 = 0 := by
    push_cast
    rw [← e0, ← e1, ← e2]
    linear_combination ((g 0).den * (g 1).den * (g 2).den : ℝ) * hg
  obtain ⟨h1, h2⟩ := core _ _ _ hrel
  have d0 := (g 0).den_nz
  have d1 := (g 1).den_nz
  have d2 := (g 2).den_nz
  have g1 : g 1 = 0 := by
    rw [← Rat.num_eq_zero]
    simpa [d0, d2] using h1
  have g2 : g 2 = 0 := by
    rw [← Rat.num_eq_zero]
    simpa [d0, d1] using h2
  have g0 : g 0 = 0 := by
    rw [g1, g2] at hg
    simpa using hg
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

end OMA.P_mo_393932

open OMA.P_mo_393932 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393932.main) := by
  intro hmain
  refine hmain 2 ![X 1, X 4] 1 one_pos ?_ indep
  rw [Filter.eventually_atTop]
  refine ⟨2, fun N hN => ?_⟩
  have hex : ∃ m : ℕ, N < (2 : ℝ) ^ (4 ^ (m + 1)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt N
    refine ⟨m, hm.trans ?_⟩
    have a1 : m < 4 ^ (m + 1) := (Nat.lt_pow_self (by norm_num)).trans
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have a2 : 4 ^ (m + 1) < 2 ^ (4 ^ (m + 1)) := Nat.lt_two_pow_self
    exact_mod_cast a1.trans a2
  classical
  obtain ⟨m, hup, hmin⟩ : ∃ m : ℕ, N < (2 : ℝ) ^ (4 ^ (m + 1)) ∧
      ∀ m' < m, ¬ N < (2 : ℝ) ^ (4 ^ (m' + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have hlow : (2 : ℝ) ^ (4 ^ m) ≤ N := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simpa using hN
    · have := not_lt.mp (hmin (m - 1) (by omega))
      rwa [Nat.sub_add_cancel hpos] at this
  have hup' : N < ((2 : ℝ) ^ (4 ^ m)) ^ 4 := by
    rw [← pow_mul, ← pow_succ]; exact hup
  have hN0 : 0 < N := by linarith
  have hexp : N ^ (-((2 : ℕ) : ℝ) - 1) = 1 / N ^ 3 := by
    rw [show (-((2 : ℕ) : ℝ) - 1) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN0.le,
      Real.rpow_natCast, one_div]
  rw [hexp]
  obtain ⟨J, hJ | hJ⟩ := Nat.even_or_odd' m
  · have ha : 4 ^ m = 1 * 16 ^ J := by rw [hJ, pow_mul]; norm_num
    rw [ha] at hlow hup'
    obtain ⟨I, t, e, tp, tl⟩ := approx_main 1 J le_rfl N hlow hup'
    refine ⟨-(I : ℤ), ![2 ^ (1 * 16 ^ J), 0], Or.inr ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · intro i
      fin_cases i
      · simpa using hlow
      · simp; linarith
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      rw [show -(I : ℝ) + ((2 : ℝ) ^ (1 * 16 ^ J) * X 1 + 0 * X 4) = t by rw [e]; ring,
        abs_of_pos tp]
      exact tl
  · have ha : 4 ^ m = 4 * 16 ^ J := by rw [hJ, pow_succ, pow_mul]; norm_num; ring
    rw [ha] at hlow hup'
    obtain ⟨I, t, e, tp, tl⟩ := approx_main 4 J (by norm_num) N hlow hup'
    refine ⟨-(I : ℤ), ![0, 2 ^ (4 * 16 ^ J)], Or.inr ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 1
      simp at this
    · intro i
      fin_cases i
      · simp; linarith
      · simpa using hlow
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      rw [show -(I : ℝ) + (0 * X 1 + (2 : ℝ) ^ (4 * 16 ^ J) * X 4) = t by rw [e]; ring,
        abs_of_pos tp]
      exact tl
