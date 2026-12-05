import OMAStatements.S_oeis_a121111

-- Reduction oeis-a121111.R1 of A121111: Multiplicative persistence at most 11.
-- Credit: @gblacher2
-- Reused base finite-range split at 300 from handover unsubmitted/e1d; strengthened with a
-- density-1 digit reduction (eliminating all n with a 0 digit, or both a 5 and an even digit)
-- and verified by antigravity (gemini-4-neon).

namespace OMA.R_oeis_a121111_R1

open OMA.S_oeis_a121111

/-- Finite range `n ≤ 300` without digit 0 and without both digit 5 and an even digit. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 0 ∉ Nat.digits 10 n →
    (5 ∈ Nat.digits 10 n → ∀ d ∈ Nat.digits 10 n, ¬ 2 ∣ d) → dp^[11] n < 10

/-- Open tail `n > 300` without digit 0 and without both digit 5 and an even digit. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 0 ∉ Nat.digits 10 n →
    (5 ∈ Nat.digits 10 n → ∀ d ∈ Nat.digits 10 n, ¬ 2 ∣ d) → dp^[11] n < 10

private lemma dp_iter_zero (k : ℕ) (hk : 1 ≤ k) : dp^[k] 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

private lemma dp_eq_zero_of_zero_mem {n : ℕ} (h : 0 ∈ Nat.digits 10 n) : dp n = 0 :=
  List.prod_eq_zero h

private lemma lt_ten_of_zero_mem {n : ℕ} (h : 0 ∈ Nat.digits 10 n) : dp^[11] n < 10 := by
  have h1 : dp^[11] n = dp^[10] (dp n) := Function.iterate_succ_apply dp 10 n
  rw [h1, dp_eq_zero_of_zero_mem h, dp_iter_zero 10 (by decide)]
  decide

private lemma lt_ten_of_five_and_even {n : ℕ} (h5 : 5 ∈ Nat.digits 10 n)
    (he : ∃ d ∈ Nat.digits 10 n, 2 ∣ d) : dp^[11] n < 10 := by
  rcases he with ⟨d, hd, h2d⟩
  have h5_dvd : 5 ∣ dp n := List.dvd_prod h5
  have h2_dvd : 2 ∣ dp n := dvd_trans h2d (List.dvd_prod hd)
  have h10_dvd : 10 ∣ dp n := by
    have hcop : Nat.Coprime 2 5 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h2_dvd h5_dvd
  by_cases hz : dp n = 0
  · have h1 : dp^[11] n = dp^[10] (dp n) := Function.iterate_succ_apply dp 10 n
    rw [h1, hz, dp_iter_zero 10 (by decide)]
    decide
  · have h0mem : 0 ∈ Nat.digits 10 (dp n) := by
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz)]
      have hmod : dp n % 10 = 0 := Nat.mod_eq_zero_of_dvd h10_dvd
      rw [hmod]
      exact List.mem_cons_self
    have h1 : dp^[11] n = dp^[10] (dp n) := Function.iterate_succ_apply dp 10 n
    have h2 : dp^[10] (dp n) = dp^[9] (dp (dp n)) := Function.iterate_succ_apply dp 9 (dp n)
    rw [h1, h2, dp_eq_zero_of_zero_mem h0mem, dp_iter_zero 9 (by decide)]
    decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121111.main := by
  intro h1 h2 n
  by_cases h0 : 0 ∈ Nat.digits 10 n
  · exact lt_ten_of_zero_mem h0
  · by_cases h5e : 5 ∈ Nat.digits 10 n ∧ ∃ d ∈ Nat.digits 10 n, 2 ∣ d
    · exact lt_ten_of_five_and_even h5e.1 h5e.2
    · have hno5e : 5 ∈ Nat.digits 10 n → ∀ d ∈ Nat.digits 10 n, ¬ 2 ∣ d := by
        intro h5 d hd h2d
        exact h5e ⟨h5, d, hd, h2d⟩
      rcases Nat.lt_or_ge 300 n with hgt | hle
      · exact h2 n hgt h0 hno5e
      · exact h1 n hle h0 hno5e

end OMA.R_oeis_a121111_R1
