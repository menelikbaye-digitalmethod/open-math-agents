import OMAStatements.S_oeis_a203774

namespace OMA.P_oeis_a203774
open OMA.S_oeis_a203774

/-- The closed form of a(m + 1): n * prod_{k = 1..n-1} (k^2 + n^2) with n = m + 1. -/
def S (m : ℕ) : ℕ := (m + 1) * ∏ k ∈ Finset.Icc 1 m, (k ^ 2 + (m + 1) ^ 2)

lemma v_succ (m : ℕ) (hm : 1 ≤ m) :
    v (m + 1) = v m * ∏ j ∈ Finset.Icc 1 m, ((j / 2) ^ 2 + ((m + 1) / 2) ^ 2) := by
  unfold v
  rw [Finset.prod_Icc_succ_top (show 2 ≤ m + 1 by omega), Nat.add_sub_cancel]

lemma v_pos (m : ℕ) : 0 < v m := by
  unfold v
  apply Finset.prod_pos
  intro k hk
  apply Finset.prod_pos
  intro j _
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have h1 : 0 < k / 2 := by omega
  exact Nat.add_pos_right _ (pow_pos h1 2)

/-- The factors for j = 2k and j = 2k + 1 are equal. -/
lemma pair_prod (N : ℕ) : ∀ m : ℕ, ∏ j ∈ Finset.Icc 1 (2 * m + 1), ((j / 2) ^ 2 + N ^ 2) =
    N ^ 2 * (∏ k ∈ Finset.Icc 1 m, (k ^ 2 + N ^ 2)) ^ 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring,
      Finset.prod_Icc_succ_top (show 1 ≤ 2 * m + 1 + 1 + 1 by omega),
      Finset.prod_Icc_succ_top (show 1 ≤ 2 * m + 1 + 1 by omega), ih,
      Finset.prod_Icc_succ_top (show 1 ≤ m + 1 by omega)]
    have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have e2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    rw [e1, e2]
    ring

lemma v_ratio (m : ℕ) : v (2 * (m + 1)) = v (2 * m + 1) * S m ^ 2 := by
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, v_succ (2 * m + 1) (by omega)]
  have e : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [e, pair_prod (m + 1) m]
  unfold S
  ring

/-- a(n) is the natural number n * prod_{k = 1..n-1} (k^2 + n^2). -/
lemma a_eq (m : ℕ) : a (m + 1) = (S m : ℝ) := by
  unfold a
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, v_ratio m]
  have hv : (v (2 * m + 1) : ℝ) ≠ 0 := by exact_mod_cast (v_pos (2 * m + 1)).ne'
  rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hv]
  exact Real.sqrt_sq (Nat.cast_nonneg _)

/-! Controls: the data of A203773 and all the data of A203774. -/

lemma S_small : S 0 = 1 ∧ S 1 = 10 ∧ S 2 = 390 ∧ S 3 = 34000 ∧ S 4 = 5255380 ∧
    S 5 = 1267531200 ∧ S 6 = 439881715000 ∧ S 7 = 207679463680000 ∧
    S 8 = 128024359806330000 ∧ S 9 = 99861207456574720000 ∧
    S 10 = 96148662977402249500000 ∧ S 11 = 112000625784958629888000000 ∧
    S 12 = 155250403381700932802965000000 := by
  decide +kernel

lemma a_val (m c : ℕ) (h : S m = c) : a (m + 1) = (c : ℝ) := by
  rw [a_eq, h]

/-! The gamma function. -/

lemma gamma_shift (z : ℂ) (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0) : ∀ m : ℕ,
    Complex.Gamma (z + ((m + 1 : ℕ) : ℂ)) =
      (∏ k ∈ Finset.Icc 1 m, (z + (k : ℂ))) * Complex.Gamma (z + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (show 1 ≤ m + 1 by omega),
      show z + ((m + 1 + 1 : ℕ) : ℂ) = z + ((m + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (hz (m + 1)), ih]
    ring

lemma ne_pos (m k : ℕ) : Complex.I * ((m + 1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
  intro h
  have h2 : (Complex.I * ((m + 1 : ℕ) : ℂ) + (k : ℂ)).im = ((m + 1 : ℕ) : ℝ) := by simp
  rw [h, Complex.zero_im] at h2
  have h3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  linarith

lemma ne_neg (m k : ℕ) : -(Complex.I * ((m + 1 : ℕ) : ℂ)) + (k : ℂ) ≠ 0 := by
  intro h
  have h2 : (-(Complex.I * ((m + 1 : ℕ) : ℂ)) + (k : ℂ)).im = -((m + 1 : ℕ) : ℝ) := by simp
  rw [h, Complex.zero_im] at h2
  have h3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  linarith

lemma sinh_ne (m : ℕ) : Complex.sinh (((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
  have e : ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) = ((((m + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, ← Complex.ofReal_sinh]
  have hx : ((m + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
  exact Complex.ofReal_ne_zero.mpr (fun h => hx (Real.sinh_eq_zero.mp h))

lemma gamma_one (m : ℕ) :
    Complex.Gamma (Complex.I * ((m + 1 : ℕ) : ℂ) + 1) *
      Complex.Gamma (-(Complex.I * ((m + 1 : ℕ) : ℂ)) + 1) =
      Complex.I * ((m + 1 : ℕ) : ℂ) * ((Real.pi : ℂ) /
        (Complex.sinh (((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) * Complex.I)) := by
  have hne : Complex.I * ((m + 1 : ℕ) : ℂ) ≠ 0 := by
    have := ne_pos m 0
    simpa using this
  rw [Complex.Gamma_add_one _ hne,
    show -(Complex.I * ((m + 1 : ℕ) : ℂ)) + 1 = 1 - Complex.I * ((m + 1 : ℕ) : ℂ) by ring,
    mul_assoc, Complex.Gamma_mul_Gamma_one_sub,
    show (Real.pi : ℂ) * (Complex.I * ((m + 1 : ℕ) : ℂ)) =
      ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I by ring, Complex.sin_mul_I]

lemma prod_pair (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (Complex.I * ((m + 1 : ℕ) : ℂ) + (k : ℂ))) *
      (∏ k ∈ Finset.Icc 1 m, (-(Complex.I * ((m + 1 : ℕ) : ℂ)) + (k : ℂ))) =
      ∏ k ∈ Finset.Icc 1 m, ((k : ℂ) ^ 2 + ((m + 1 : ℕ) : ℂ) ^ 2) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  linear_combination (-(((m + 1 : ℕ) : ℂ)) ^ 2) * Complex.I_sq

lemma S_cast (m : ℕ) : (((S m : ℕ) : ℝ) : ℂ) =
    ((m + 1 : ℕ) : ℂ) * ∏ k ∈ Finset.Icc 1 m, ((k : ℂ) ^ 2 + ((m + 1 : ℕ) : ℂ) ^ 2) := by
  unfold S
  norm_cast

theorem prove_main : ∀ n : ℕ, 1 ≤ n →
    ((a n : ℝ) : ℂ) = Complex.Gamma ((1 - Complex.I) * (n : ℂ)) *
      Complex.Gamma ((1 + Complex.I) * (n : ℂ)) *
      Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) / (Real.pi : ℂ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hA := gamma_shift (Complex.I * ((m + 1 : ℕ) : ℂ)) (ne_pos m) m
  have hB := gamma_shift (-(Complex.I * ((m + 1 : ℕ) : ℂ))) (ne_neg m) m
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsh := sinh_ne m
  rw [a_eq, S_cast,
    show (1 - Complex.I) * ((m + 1 : ℕ) : ℂ) =
      -(Complex.I * ((m + 1 : ℕ) : ℂ)) + ((m + 1 : ℕ) : ℂ) by ring,
    show (1 + Complex.I) * ((m + 1 : ℕ) : ℂ) =
      Complex.I * ((m + 1 : ℕ) : ℂ) + ((m + 1 : ℕ) : ℂ) by ring, hA, hB, ← prod_pair m]
  have hG := gamma_one m
  generalize Complex.Gamma (Complex.I * ((m + 1 : ℕ) : ℂ) + 1) = GA at hG ⊢
  generalize Complex.Gamma (-(Complex.I * ((m + 1 : ℕ) : ℂ)) + 1) = GB at hG ⊢
  generalize (∏ k ∈ Finset.Icc 1 m, (Complex.I * ((m + 1 : ℕ) : ℂ) + (k : ℂ))) = PA
  generalize (∏ k ∈ Finset.Icc 1 m, (-(Complex.I * ((m + 1 : ℕ) : ℂ)) + (k : ℂ))) = PB
  generalize Complex.sinh (((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) = sh at hG hsh ⊢
  have hI := Complex.I_ne_zero
  have key : PB * GB * (PA * GA) * sh / (Real.pi : ℂ) =
      PA * PB * (GA * GB) * sh / (Real.pi : ℂ) := by ring
  rw [key, hG]
  field_simp

end OMA.P_oeis_a203774

theorem OMA.solution : type_of% @OMA.S_oeis_a203774.main := OMA.P_oeis_a203774.prove_main
