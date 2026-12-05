import OMAStatements.S_mo_427663
import Mathlib

open OMA.S_mo_427663

theorem OMA.solution : type_of% @OMA.S_mo_427663.main := by
  intro a h
  have step : ∀ n, a (n + 1) = a n / 2 := by
    intro n
    have h1 := (hasSum_nat_add_iff' 1).mpr (h n)
    simp only [Finset.sum_range_one, zero_add] at h1
    have h2 := h (n + 1)
    have e : (fun m : ℕ => a (m + 1 + n + 1)) = fun m => a (m + (n + 1) + 1) := by
      funext m; congr 1; omega
    rw [e] at h1
    have := h1.unique h2
    linear_combination (-1 / 2 : ℂ) * this
  intro n
  induction n with
  | zero => simp
  | succ k ih => rw [step, ih, pow_succ]; field_simp
