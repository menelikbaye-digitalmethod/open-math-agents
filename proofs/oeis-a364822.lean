import OMAStatements.S_oeis_a364822

open Finset PowerSeries OMA.S_oeis_a364822

private lemma a_rec (n : ℕ) : a n = 2 * ∑ k ∈ range n, (if Even k then 0 else n.choose k * a (n - k)) +
    if Even n then 1 else 2 := by
  rw [a, show egf = coshSeries + 2 * (sinhSeries * egf) by
    unfold egf
    linear_combination coshSeries * PowerSeries.inv_mul_cancel (1 - 2 * sinhSeries) (by simp [sinhSeries]), ← map_ofNat C 2, map_add, coeff_C_mul]
  simp [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sinhSeries, coshSeries, mul_sum, mul_add, mul_ite, Nat.factorial_ne_zero, sum_range_succ, show constantCoeff egf = 1 by simp [egf, coshSeries, sinhSeries]]
  rw [add_left_comm]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [a, ← Nat.choose_mul_factorial_mul_factorial (mem_range.1 hk).le]
    split_ifs <;> push_cast <;> field_simp
  split_ifs <;> field_simp <;> simp

private lemma key (n d : ℕ) (hd : d ≠ 0) (h : ∀ i < n, Odd i → d ∣ n.choose i) :
    ∃ z : ℤ, a n = z ∧ (d : ℤ) ∣ z - if Even n then 1 else 2 := by
  induction' n using Nat.strong_induction_on with n ih generalizing d
  obtain ⟨w, hw⟩ : (a n - if Even n then 1 else 2) / d ∈ (⊥ : Subring ℚ) := by
    rw [a_rec, add_sub_cancel_right, mul_div_assoc, sum_div]
    refine mul_mem (by simp) (sum_mem fun k hk => ?_)
    split_ifs with he
    · simp
    simp at he hk
    obtain ⟨c, hc⟩ := h k hk he
    obtain ⟨z, hz, -⟩ := ih _ (Nat.sub_lt_self he.pos hk.le) 1 one_ne_zero (by simp)
    exact ⟨c * z, by simp [hc, hz]; field_simp⟩
  refine ⟨(if Even n then 1 else 2) + d * w, ?_, ⟨w, by ring⟩⟩
  simp [eq_div_iff, hd] at hw
  push_cast
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a364822.main :=
  ⟨fun p hp h2 => by simpa [hp.even_iff, h2.ne'] using key p p hp.ne_zero fun i hi he => hp.dvd_choose_self he.pos.ne' hi,
   fun m => by
    have := key (2 ^ m) (2 ^ m) (by simp) fun i _ he => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 he.pos
      exact ((Nat.coprime_two_left.2 he).pow_left m).dvd_of_dvd_mul_right ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow ▸ Nat.add_one_mul_choose_eq (2 ^ m - 1) j).symm⟩
    cases m <;> simpa [Nat.even_pow] using this⟩
