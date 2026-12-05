import OMAStatements.S_mo_491488

open MeasureTheory ProbabilityTheory
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_491488.main := by
  intro Ω mΩ P X n p hX t
  dsimp only
  let q := 1 - (p : ℝ)
  let w (j k : ℕ) := (j.choose k : ℝ) * (p : ℝ)^k * q^(j-k)
  let y (k : ℕ) := 1 / (1 + (k : ℝ))
  have total (j : ℕ) : ∑ k ∈ Finset.range (j+1), w j k = 1 := by
    have he := add_pow (p : ℝ) q j
    have hpq : (p : ℝ) + q = 1 := by dsimp [q]; ring
    rw [hpq, one_pow] at he
    simpa only [w, mul_comm, mul_left_comm, mul_assoc] using he.symm
  have exactMGF : (∫ ω, Real.exp (t / (1 + (X ω : ℝ))) ∂P) =
      ∑ k ∈ Finset.range (n+1), w n k * Real.exp (t / (1 + (k : ℝ))) := by
    let f (k : ℕ) := Real.exp (t / (1 + (k : ℝ)))
    calc
      _ = ∫ k, f k ∂(binomial n p) := hX.integral_comp (f := f) .of_discrete
      _ = _ := by rw [integral_binomial, ← Nat.range_succ_eq_Iic]; rfl
  refine ⟨exactMGF, ?_⟩
  have firstMoment : (∑ k ∈ Finset.range (n+1), w n k * y k) =
      if (p : ℝ) = 0 then 1 else (1-q^(n+1)) / (((n : ℝ)+1) * p) := by
    by_cases hz : (p : ℝ) = 0
    · rw [if_pos hz, Finset.sum_eq_single 0]
      · simp [w, q, y, hz]
      · intro k _ hk
        simp [w, hz, zero_pow hk]
      · simp
    · rw [if_neg hz]
      apply (eq_div_iff (mul_ne_zero (by positivity) hz)).mpr
      have reindex (k : ℕ) : w n k * y k * (((n : ℝ)+1)*p) = w (n+1) (k+1) := by
        have hc : ((n : ℝ)+1) * n.choose k = ((n+1).choose (k+1) : ℝ) * ((k : ℝ)+1) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n k
        change ((n.choose k : ℝ) * (p : ℝ)^k * q^(n-k)) *
          (1 / (1+(k : ℝ))) * (((n : ℝ)+1)*p) =
          ((n+1).choose (k+1) : ℝ) * (p : ℝ)^(k+1) * q^(n+1-(k+1))
        rw [pow_succ, Nat.add_sub_add_right]
        calc
          _ = (((n : ℝ)+1)*n.choose k) * ((p : ℝ)^k*p*q^(n-k)) /
            ((k : ℝ)+1) := by rw [add_comm 1 (k : ℝ)]; ring
          _ = _ := by rw [hc]; field_simp <;> ring
      rw [Finset.sum_mul]
      simp_rw [reindex]
      have he := total (n+1)
      rw [Finset.sum_range_succ'] at he
      simpa [w] using (eq_sub_iff_add_eq.mpr he :
        (∑ k ∈ Finset.range (n+1), w (n+1) (k+1)) = 1 - w (n+1) 0)
  rw [exactMGF, ← firstMoment]
  have chord (k : ℕ) : Real.exp (t / (1 + (k : ℝ))) ≤ 1 + (Real.exp t - 1) * y k := by
    have h0 : 0 ≤ y k := by dsimp [y]; positivity
    have h1 : y k ≤ 1 := by
      dsimp [y]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg k)) (by positivity)
    have he := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 (y k))
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at he
    calc
      _ = Real.exp (y k * t) := by congr 1; simp only [y, div_eq_mul_inv, one_mul]; ring
      _ ≤ (1 - y k) + y k * Real.exp t := he
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), w n k * (1 + (Real.exp t-1)*y k) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (chord k) ?_
      have hq : 0 ≤ q := sub_nonneg.mpr p.2.2
      have hp := p.2.1
      dsimp [w]
      positivity
    _ = _ := by
      simp_rw [mul_add, mul_one, mul_left_comm (w n _) (Real.exp t-1)]
      rw [Finset.sum_add_distrib, total, ← Finset.mul_sum]
