import OMAStatements.S_oeis_a378277

namespace OMA.P_oeis_a378277

open Nat

lemma cassini (m : ℕ) :
    ((fib (m + 1) : ℚ)) ^ 2 - (fib m : ℚ) * (fib (m + 2) : ℚ) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ (-1 : ℚ), ← ih]; push_cast [fib_add_two]; ring

lemma fib_pos' (m : ℕ) : (0 : ℚ) < fib (m + 1) := by
  exact_mod_cast fib_pos.mpr (by omega)

/-- The partial alternating sum over the subdiagonal entries. -/
lemma key (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (-1 : ℚ) ^ (k + 1) / ((fib k : ℚ) * (fib (k + 2) : ℚ)) +
      (-1 : ℚ) ^ m / ((fib (m + 1) : ℚ) * (fib (m + 2) : ℚ)) =
      ((fib (m + 1) : ℚ) - fib m) / (fib (m + 2) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), eq_sub_of_add_eq ih, pow_succ (-1 : ℚ) (m + 1), pow_succ (-1 : ℚ) m, ← cassini m]
    have ha := fib_pos' m
    have hb := fib_pos' (m + 1)
    push_cast [fib_add_two]
    have hc : (fib m : ℚ) + fib (m + 1) ≠ 0 := by positivity
    have hd : (fib m : ℚ) + (fib m + fib (m + 1)) ≠ 0 := by positivity
    have he : (fib m : ℚ) + fib (m + 1) + (fib m + fib (m + 1)) ≠ 0 := by positivity
    field_simp
    ring

end OMA.P_oeis_a378277

theorem OMA.solution : type_of% @OMA.S_oeis_a378277.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl fun k hk => by
    rw [OMA.S_oeis_a378277.T, if_neg (by simp at hk; omega)]]
  have hk := OMA.P_oeis_a378277.key m
  unfold OMA.S_oeis_a378277.T OMA.S_oeis_a378277.fibSub2
  rw [if_pos rfl]
  rcases m with _ | m
  · simp
  · rw [if_neg (by omega), show m + 1 + 1 - 2 = m by omega]
    push_cast [Nat.fib_add_two] at hk ⊢
    linear_combination hk
