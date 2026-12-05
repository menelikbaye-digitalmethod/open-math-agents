import OMAStatements.S_arxiv_2405_12013

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12013.main := by
  intro n c₁ c₂ d _ _ hcn hd hquad k _ hkn
  have hL : ∑ i ∈ Finset.range k, d i ≤ (k : ℤ) * c₁ := by
    calc ∑ i ∈ Finset.range k, d i ≤ ∑ _ ∈ Finset.range k, c₁ :=
          Finset.sum_le_sum fun i hi => (hd i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)).2
      _ = (k : ℤ) * c₁ := by simp
  have hR : ((n : ℤ) - k) * min c₂ (k : ℤ) ≤
      ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
    calc ((n : ℤ) - k) * min c₂ (k : ℤ) = ∑ _ ∈ Finset.range (n - k), min c₂ (k : ℤ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hkn]
      _ ≤ ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) :=
          Finset.sum_le_sum fun i hi =>
            min_le_min_right (k : ℤ) (hd (k + i) (by have := Finset.mem_range.mp hi; omega)).1
  rcases le_or_gt (k : ℤ) c₂ with hkc | hkc
  · rw [min_eq_right hkc] at hR
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k by omega) (show (0 : ℤ) ≤ (n : ℤ) - 1 - c₁ by omega)]
  · rw [min_eq_left hkc.le] at hR; nlinarith [sq_nonneg (2 * (k : ℤ) - c₁ - c₂ - 1)]
