import OMAStatements.S_oeis_a265380

-- Credit: @anmolspace
-- Colin Barker's middle-column conjectures for Rule 158 (OEIS A265380).
-- The cell definitions are those of @snoozingnewt's statement.

open OMA.S_oeis_a265380

private def L0 (t i : ℤ) : Prop :=
  -t ≤ i ∧ i ≤ t ∧
    (if t % 2 = 0 then (i+t) % 4 ≠ 3
     else i = -t ∨ (i+t) % 4 = 1 ∨ (i+t) % 4 = 2)

private lemma L1 (l c r : Bool) :
    ruleOut 158 l c r = true ↔
      ((¬l = true) ∧ (c = true ∨ r = true)) ∨
      (l = true ∧ (c = true ↔ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

private lemma L2 (t i : ℤ) (ht : 0 ≤ t) :
    ((¬ L0 t (i-1)) ∧ (L0 t i ∨ L0 t (i+1)) ∨
      L0 t (i-1) ∧ (L0 t i ↔ L0 t (i+1))) ↔ L0 (t+1) i := by
  unfold L0
  split_ifs <;> omega

private lemma L3 (t : ℕ) (i : ℤ) : cell 158 t i = true ↔ L0 t i := by
  induction t generalizing i with
  | zero => simp [cell, L0]; omega
  | succ t ih =>
    simp only [cell, L1, ih, Nat.cast_succ]
    exact L2 _ _ (by positivity)

private lemma L4 (t : ℕ) : cell 158 t 0 = true ↔ t % 4 ≠ 3 := by
  rw [L3]
  unfold L0
  split_ifs <;> omega

private def L5 (n : ℕ) : ℤ := if n % 4 = 3 then 0 else 1

private lemma L6 (n : ℕ) : a (n+1) = 10 * a n + L5 (n+1) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [show n+1-t = n-t+1 by omega, pow_succ]
    split <;> ring
  · simp only [Nat.sub_self, pow_zero, L4, L5]
    split_ifs <;> omega

private lemma L7 (n : ℕ) (hn : 4 < n) :
    a n = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 5 := ⟨n-5, by omega⟩
  simp only [show q+5-1 = q+4 by omega, show q+5-4 = q+1 by omega,
    show q+5-5 = q by omega]
  rw [L6 (q+4), L6 q]
  unfold L5
  split_ifs <;> omega

private lemma L8 : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 111 ∧ a 3 = 1110 ∧ a 4 = 11101 := by
  decide +kernel

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265380.main := by
  refine ⟨L7, ?_⟩
  let F : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  change F * _ = _
  have product : F * ((1-X)*(1+X)*(1-10*X)*(1+X^2)) =
      F - 10 • (F * X^1) - F * X^4 + 10 • (F * X^5) := by ring
  rw [product]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', F, coeff_mk,
    coeff_one, coeff_X, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases h : 4 < n
  · simp (disch := omega) only [if_pos, if_neg, zero_add]
    have hr := congrArg (Int.cast : ℤ → ℚ) (L7 n h)
    push_cast at hr
    linarith
  · interval_cases n <;> norm_num [L8]
