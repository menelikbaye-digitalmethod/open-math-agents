import OMAStatements.S_mo_248032

private noncomputable def geomPart (z : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, z^j

private noncomputable def energy (z : ℂ) : ℕ → ℝ
  | 0 => 0
  | k+1 => energy z k + 1 + 2 * (z * geomPart z k).re

private lemma geomPart_next (z : ℂ) (k : ℕ) :
    geomPart z (k+1) = z * geomPart z k + 1 := by
  simp only [geomPart, Finset.sum_range_succ', pow_zero, Finset.mul_sum, pow_succ']

private lemma energy_pos (z : ℂ) (hz : Complex.normSq z ≤ 1) (k : ℕ) :
    Complex.normSq (geomPart z k) ≤ energy z k := by
  induction k with
  | zero => simp [geomPart, energy]
  | succ k ih =>
    rw [geomPart_next, Complex.normSq_add, Complex.normSq_mul, energy]
    simp only [map_one, mul_one, Complex.normSq_one]
    nlinarith [mul_le_mul_of_nonneg_right hz (Complex.normSq_nonneg (geomPart z k))]

private noncomputable def point (x d : ℝ) : ℂ := Complex.exp ⟨-x^2*d, x*d⟩

private lemma disk (x d : ℝ) (hd : 0 ≤ d) : Complex.normSq (point x d) ≤ 1 := by
  have hn : ‖point x d‖ ≤ 1 := by
    rw [point, Complex.norm_exp, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hd
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (point x d)]

private lemma sample (x d : ℝ) (hd : 0 ≤ d) (j : ℕ) :
    ((point x d)^j).re =
      Real.cos (x * (Real.sqrt ((j : ℝ)*d))^2) /
        Real.exp ((x * Real.sqrt ((j : ℝ)*d))^2) := by
  rw [point, ← Complex.exp_nat_mul, Complex.exp_re, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.mul_im, zero_add, add_zero]
  rw [show (j : ℝ) * (-x^2*d) = -(x^2*(j*d)) by ring, Real.exp_neg]
  rw [show (j : ℝ) * (x*d) = x*(j*d) by ring]
  ring

private lemma fejer_bound (M q : ℕ) (z : Fin M → ℂ)
    (h : ∀ j : ℕ, 0 < j → j ≤ q → ∑ i, (z i ^ j).re ≤ -(1/2 : ℝ)) :
    ∀ k ≤ q+1, ∑ i, energy (z i) k ≤ (k : ℝ)*M - (k : ℝ)*(k-1)/2 := by
  intro k
  induction k with
  | zero => simp [energy]
  | succ k ih =>
    intro hk
    have partialBound : ∑ i, (z i * geomPart (z i) k).re ≤ (k : ℝ) * (-(1/2 : ℝ)) := by
      simp only [geomPart, Finset.mul_sum, Complex.re_sum, ← pow_succ']
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum (fun j hj => h (j+1) (by omega) (by
        have := Finset.mem_range.mp hj
        omega))).trans_eq (by simp)
    have hp := ih (by omega)
    simp only [energy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_succ]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_248032.main := by
  intro M x L A hL h
  by_contra! hbad
  let q := 2*M+1
  have hq : (q : ℝ) = 2*(M : ℝ)+1 := by simp [q]
  have hqp : 0 < (q : ℝ) := by rw [hq]; positivity
  have hgap : L^2 < (L^A)^2 / (q : ℝ) := (lt_div_iff₀ hqp).mpr (by rw [hq, mul_comm]; exact hbad)
  obtain ⟨d, hlo, hhi⟩ := exists_between hgap
  have hd : 0 < d := (sq_nonneg L).trans_lt hlo
  have hu := (lt_div_iff₀ hqp).mp hhi
  let z := fun i : Fin M => point (x i) d
  have sampleBound (j : ℕ) (hj : 0 < j) (hjq : j ≤ q) : ∑ i, (z i ^ j).re ≤ -(1/2 : ℝ) := by
    simp only [z, sample _ _ hd.le]
    apply h
    · apply (Real.lt_sqrt (by positivity)).mpr
      exact hlo.trans_le (le_mul_of_one_le_left hd.le (by exact_mod_cast hj))
    · apply (Real.sqrt_lt' (Real.rpow_pos_of_pos hL A)).mpr
      have hcast : (j : ℝ) ≤ q := by exact_mod_cast hjq
      exact (mul_le_mul_of_nonneg_right hcast hd.le).trans_lt (by linarith)
  have upper := fejer_bound M q z sampleBound (q+1) le_rfl
  have lower : 0 ≤ ∑ i, energy (z i) (q+1) := Finset.sum_nonneg (fun i _ =>
    (Complex.normSq_nonneg _).trans (energy_pos _ (disk _ _ hd.le) _))
  push_cast at upper
  rw [hq] at upper
  nlinarith [Nat.cast_nonneg (α := ℝ) M]
