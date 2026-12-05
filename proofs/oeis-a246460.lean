import OMAStatements.S_oeis_a246460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a246460.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let a (j : ℕ) : ℤ := (k.choose j : ℤ) * ((k + 1 + j).choose j : ℤ)
  have adj (j : ℕ) (hj : j < k + 1) :
      ((j : ℤ) + 1) ^ 2 * (a j + a (j + 1)) = ((k : ℤ) + 1) ^ 2 * a j := by
    have h1 := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq k j)
    have h2 := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (k + 1 + j) j)
    push_cast [Nat.cast_sub (by omega : j ≤ k)] at h1 h2
    simp only [a] at *
    linear_combination (((k + 1 + (j + 1)).choose (j + 1) : ℤ) * ((j : ℤ) + 1)) * h1 +
      (-(k.choose j : ℤ) * ((k : ℤ) - j)) * h2
  have key (m : ℕ) (hm : m ≤ k + 1) : ∑ j ∈ Finset.range m, (2 * (j : ℤ) + 1) * a j ^ 2 =
      ((k : ℤ) + 1) ^ 2 * ∑ j ∈ Finset.range m, a j * (a j - a (j + 1)) + (m : ℤ) ^ 2 * a m ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      push_cast
      linear_combination (a m - a (m + 1)) * adj m (by omega)
  have := key (k + 1) le_rfl
  simp [a] at this
  refine Int.natCast_dvd_natCast.mp ⟨∑ j ∈ Finset.range (k + 1), a j * (a j - a (j + 1)), ?_⟩
  push_cast
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by ring
