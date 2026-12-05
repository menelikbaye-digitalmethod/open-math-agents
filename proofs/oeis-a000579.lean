import OMAStatements.S_oeis_a000579

open Finset OMA.S_oeis_a000579

private theorem shiftedChoose (n a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ range (n + 1), (j + a).choose b = (n + a + 1).choose (b + 1) := by
  induction n with
  | zero => simp [Nat.choose_succ_succ', Nat.choose_eq_zero_of_lt (by omega : a < b + 1)]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.succ_add, add_comm]
    exact (Nat.choose_succ_succ' _ _).symm

private theorem weightedChoose (n r : ℕ) :
    ∑ x ∈ range (n + 1), x * (n - x + r).choose (2 * r) =
      (n + r + 1).choose (2 * r + 2) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : r + 1 < 2 * r + 2)]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [zero_mul, add_zero, Nat.succ_sub_succ_eq_sub, add_one_mul, sum_add_distrib, ih]
    have h := sum_range_reflect (fun i => (i + r).choose (2 * r)) (n + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, shiftedChoose n r (2 * r) (by omega), Nat.succ_add, add_comm]
    exact (Nat.choose_succ_succ' _ _).symm

-- One weighted summation removes a variable and raises the lower index by two.
private def coefficient (n s r : ℕ) : ℕ :=
  if s ≤ n then (n - s + r).choose (2 * r) else 0

private theorem sumCoefficient (n s r : ℕ) :
    ∑ x ∈ range (n + 1), x * coefficient n (s + x) r = coefficient n s (r + 1) := by
  by_cases hs : s ≤ n
  · rw [← sum_subset (range_mono (by omega : n - s + 1 ≤ n + 1))
      (fun x _ hx => by simp [coefficient, show ¬ s + x ≤ n by simp only [mem_range] at hx; omega])]
    rw [show coefficient n s (r + 1) = (n - s + r + 1).choose (2 * r + 2) by
      simp [coefficient, hs, Nat.mul_add, Nat.add_assoc], ← weightedChoose]
    exact sum_congr rfl fun x hx => by
      simp [coefficient, show s + x ≤ n by have := mem_range.mp hx; omega, Nat.sub_sub]
  · simp only [coefficient, if_neg hs]
    exact sum_eq_zero fun x _ => by simp [show ¬ s + x ≤ n by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a000579.main := by
  intro n
  unfold weightedTripleSimplexSum
  have term (k l m : ℕ) :
      (if k + l + m ≤ n then k * l * m else 0) =
        k * l * (m * coefficient n (k + l + m) 0) := by
    by_cases h : k + l + m ≤ n <;> simp [coefficient, h]
  simp_rw [term, mul_assoc, ← mul_sum, sumCoefficient]
  simpa [coefficient] using (sumCoefficient n 0 2).symm
