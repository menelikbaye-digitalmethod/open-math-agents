import OMAStatements.S_oeis_a067864

-- Reduction oeis-a067864.R1 of A067864: Numbers k such that k divides the sum of digits of 6^k.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `s(k)` for the decimal digit sum of `6 ^ k`.

* Size: `6 ^ 5 < 10 ^ 4`, so `6 ^ k` has at most `4 (k / 5) + 4` digits and
  `5 s(k) ≤ 36 k + 180`, i.e. `s(k) ≤ 7.2 k + 36`.
  Also `s(k) > 0` (the leading digit is nonzero). So for `k > 63`, `k ∣ s(k)` forces
  `s(k) = j k` with `1 ≤ j ≤ 7`.
* Residues: `s(k) ≡ 6 ^ k ≡ 0 (mod 9)` for `k ≥ 2`. Hence `9 ∣ j k`: every `k` not divisible
  by `3` is excluded outright, `j ∈ {3, 6}` needs `3 ∣ k`, and the other `j` need `9 ∣ k`.

What is left is, for each ratio `j`, that `s(k) = j k` happens only finitely often. The
expected value of `s(k)` is about `4.5 · log10 6 · k ≈ 3.5 k`, so every case is a large
deviation of the digits of `6 ^ k`. The cases are grouped by how far `j` is from `3.5`.
-/

namespace OMA.R_oeis_a067864_R1

/-- Very small digit sums: `s(k) = k` or `s(k) = 2 k`, with `9 ∣ k`. -/
def H1 : Prop := {k : ℕ | 9 ∣ k ∧ (OMA.S_oeis_a067864.digitSum (6 ^ k) = k ∨
    OMA.S_oeis_a067864.digitSum (6 ^ k) = 2 * k)}.Finite

/-- Digit sum `3 k` (just below average), with `3 ∣ k`. -/
def H2 : Prop := {k : ℕ | 3 ∣ k ∧ OMA.S_oeis_a067864.digitSum (6 ^ k) = 3 * k}.Finite

/-- Digit sum `4 k` (just above average), with `9 ∣ k`. -/
def H3 : Prop := {k : ℕ | 9 ∣ k ∧ OMA.S_oeis_a067864.digitSum (6 ^ k) = 4 * k}.Finite

/-- Very large digit sums: `5 k` or `7 k` with `9 ∣ k`, or `6 k` with `3 ∣ k`. -/
def H4 : Prop := {k : ℕ | (9 ∣ k ∧ (OMA.S_oeis_a067864.digitSum (6 ^ k) = 5 * k ∨
    OMA.S_oeis_a067864.digitSum (6 ^ k) = 7 * k)) ∨
    (3 ∣ k ∧ OMA.S_oeis_a067864.digitSum (6 ^ k) = 6 * k)}.Finite

/-- `6 ^ k` has at most `4 (k / 5) + 4` decimal digits. -/
lemma len_le (k : ℕ) : (Nat.digits 10 (6 ^ k)).length ≤ 4 * (k / 5) + 4 := by
  rw [Nat.digits_length_le_iff (by norm_num : 1 < 10)]
  have hk : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
  have h1 : 6 ^ k = (6 ^ 5) ^ (k / 5) * 6 ^ (k % 5) := by
    rw [← pow_mul, ← pow_add, hk]
  have h2 : (6 ^ 5) ^ (k / 5) ≤ (10 ^ 4) ^ (k / 5) := Nat.pow_le_pow_left (by norm_num) _
  have h3 : 6 ^ (k % 5) < 10 ^ 4 := by
    have : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    calc 6 ^ (k % 5) ≤ 6 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 10 ^ 4 := by norm_num
  have h4 : (10 : ℕ) ^ (4 * (k / 5) + 4) = (10 ^ 4) ^ (k / 5) * 10 ^ 4 := by
    rw [pow_add, pow_mul]
  rw [h1, h4]
  calc (6 ^ 5) ^ (k / 5) * 6 ^ (k % 5) ≤ (10 ^ 4) ^ (k / 5) * 6 ^ (k % 5) :=
        Nat.mul_le_mul_right _ h2
    _ < (10 ^ 4) ^ (k / 5) * 10 ^ 4 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)

/-- The digit sum `s` of `6 ^ k` satisfies `5 s ≤ 36 k + 180`. -/
lemma ds_le (k : ℕ) : 5 * OMA.S_oeis_a067864.digitSum (6 ^ k) ≤ 36 * k + 180 := by
  unfold OMA.S_oeis_a067864.digitSum
  have hlen := len_le k
  have hsum : (Nat.digits 10 (6 ^ k)).sum ≤ (Nat.digits 10 (6 ^ k)).length • 9 :=
    List.sum_le_card_nsmul _ 9 (fun x hx => by
      have := Nat.digits_lt_base (by norm_num) hx
      omega)
  rw [smul_eq_mul] at hsum
  have : 5 * (k / 5) ≤ k := Nat.mul_div_le k 5
  omega

/-- The digit sum of `6 ^ k` is positive. -/
lemma ds_pos (k : ℕ) : 0 < OMA.S_oeis_a067864.digitSum (6 ^ k) := by
  unfold OMA.S_oeis_a067864.digitSum
  have hne : 6 ^ k ≠ 0 := by positivity
  have hl := Nat.getLast_digit_ne_zero 10 hne
  have hmem := List.getLast_mem ((Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hne)
  have := List.le_sum_of_mem hmem
  omega

/-- For `k ≥ 2` the digit sum of `6 ^ k` is divisible by `9`. -/
lemma ds_mod9 (k : ℕ) (hk : 2 ≤ k) : 9 ∣ OMA.S_oeis_a067864.digitSum (6 ^ k) := by
  unfold OMA.S_oeis_a067864.digitSum
  have h := Nat.modEq_nine_digits_sum (6 ^ k)
  have h9 : 9 ∣ 6 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [pow_add]
    exact Dvd.dvd.mul_left (by norm_num) _
  exact (Nat.modEq_zero_iff_dvd).mp (h.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h9))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a067864.main := by
  intro h1 h2 h3 h4
  unfold H1 H2 H3 H4 at *
  apply ((((h1.union h2).union h3).union h4).union (Set.finite_Iic 63)).subset
  intro k hk
  obtain ⟨_, hdvd⟩ := hk
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic]
  by_cases hk : k ≤ 63
  · exact Or.inr hk
  rw [not_le] at hk
  left
  obtain ⟨j, hj⟩ := hdvd
  have hle := ds_le k
  have hpos := ds_pos k
  have h9 := ds_mod9 k (by omega)
  have hj7 : j ≤ 7 := by
    by_contra hc
    rw [not_le] at hc
    have : k * 8 ≤ k * j := Nat.mul_le_mul_left k hc
    omega
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.mul_zero] at hj
      omega
    · exact h
  rw [hj] at h9 hle
  interval_cases j
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, Or.inl (by omega)⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, Or.inr (by omega)⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩)

end OMA.R_oeis_a067864_R1
