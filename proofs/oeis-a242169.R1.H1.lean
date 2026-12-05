import OMAReductions.R_oeis_a242169_R1

-- Step H1 of reduction oeis-a242169.R1 (reductions/oeis-a242169.R1.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a242169

-- The rational telescoping certificate for the recurrence.
private def Pc (n k : ℚ) : ℚ :=
  k ^ 3 * (72 + 272 * n + 402 * n ^ 2 + 290 * n ^ 3 + 102 * n ^ 4 + 14 * n ^ 5) -
  k ^ 4 * (78 + 249 * n + 291 * n ^ 2 + 147 * n ^ 3 + 27 * n ^ 4) +
  k ^ 5 * (30 + 78 * n + 66 * n ^ 2 + 18 * n ^ 3) -
  k ^ 6 * (4 + 8 * n + 4 * n ^ 2)

private def H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

private lemma c1 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
  have h := Nat.choose_mul_succ_eq (n + 1) k
  have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  field_simp; linarith

private lemma c0 (n k : ℕ) (hk : k ≤ n + 2) :
    (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · have hk2 : k = n + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; ring
  · have h1 := Nat.choose_mul_succ_eq n k
    have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [c1 n k hk] at h'
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at h' ⊢; linear_combination h'

private lemma cs (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) k
  have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma term (n k : ℕ) (hk : k ≤ n + 2) :
    8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
  unfold H
  rw [cs n k hk, c0 n k hk, c1 n k hk]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  unfold Pc
  push_cast
  field_simp
  ring

private lemma ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
  induction e with
  | zero => unfold franel; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
    (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
  have htel := Finset.sum_range_sub (H n) (n + 3)
  have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
      + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
    rw [← htel]
    exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
  have h0 : H n 0 = 0 := by simp [H, Pc]
  have h3 : H n (n + 3) = 0 := by simp [H]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h3] at hsum
  rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
    show n + 2 + 1 + 0 = n + 3 by omega]
  linarith

theorem OMA.solution : OMA.R_oeis_a242169_R1.H1 := by
  intro n
  exact_mod_cast frec n
