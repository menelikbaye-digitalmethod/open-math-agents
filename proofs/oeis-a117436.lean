import OMAStatements.S_oeis_a117436

open OMA.S_oeis_a117436 PowerSeries

private theorem factorial_rise (k d : ℕ) :
    (k.factorial : ℚ) * (∏ i ∈ Finset.range d, ((k : ℚ) + i + 1)) =
      ((k+d).factorial : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a117436.main := by
  intro d
  refine ⟨(-1 : ℚ)^d * (d.factorial : ℚ) * coeff d sec2, ?_⟩
  intro k
  have hg : ∏ i ∈ Finset.range d, (-((k : ℚ) + 1) - i) =
      (-1 : ℚ)^d * ∏ i ∈ Finset.range d, ((k : ℚ) + i + 1) := by
    calc
      _ = ∏ i ∈ Finset.range d, (-1 : ℚ) * ((k : ℚ) + i + 1) := by
        apply Finset.prod_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have hd : (d.factorial : ℚ) ≠ 0 := by positivity
  have hs : ((-1 : ℚ)^d) * (-1)^d = 1 := by rw [← mul_pow]; norm_num
  have hl : coeff (k+d) (X^k * sec2) = coeff d sec2 := by
    rw [mul_comm, coeff_mul_X_pow', if_pos (by omega), show k+d-k=d by omega]
  unfold T gbinom
  rw [map_smul, smul_eq_mul, hl, hg]
  rw [← factorial_rise k d]
  let rising := ∏ i ∈ Finset.range d, ((k : ℚ) + i + 1)
  change (k.factorial : ℚ) * rising * (1 / (k.factorial : ℚ) * coeff d sec2) =
    (-1 : ℚ)^d * (d.factorial : ℚ) * coeff d sec2 * ((-1)^d * rising / (d.factorial : ℚ))
  calc
    _ = rising * coeff d sec2 := by field_simp <;> ring
    _ = ((-1 : ℚ)^d * (-1)^d) * (rising * coeff d sec2) := by rw [hs, one_mul]
    _ = _ := by field_simp <;> ring