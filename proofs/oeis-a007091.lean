import OMAStatements.S_oeis_a007091

open Nat OMA.S_oeis_a007091

-- Recursion on k with n = k/2 (carry k%2): one recursive call at (k/10, n/10) rewrites the digit
-- predicate, then omega; the range of a is the numbers whose decimal digits are all below 5.
theorem key (k n : ℕ) (e : k / 2 = n) : (digits 10 k).sum ≤ 2 * (digits 10 n).sum + k % 2 ∧
    (2 * (digits 10 n).sum + k % 2 = (digits 10 k).sum ↔ ∀ d ∈ digits 10 n, d < 5) := by
  by_cases h : k < 2
  · subst e; interval_cases k <;> simp
  have := key (k / 10) (n / 10) (by omega)
  rw [digits_def' (by decide) (by omega : 0 < n), digits_def' (by decide) (by omega : 0 < k)]
  simp only [List.sum_cons, List.forall_mem_cons, ← this.2]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a007091.main := fun n =>
  Iff.trans (b := ∀ d ∈ digits 10 n, d < 5) ⟨by rintro ⟨m, rfl⟩; rw [a, digits_ofDigits _ (by decide) _ (fun l hl => (digits_lt_base' hl).trans (by decide)) fun h => getLast_digit_ne_zero _ (mt (· ▸ rfl) h)]; exact fun d => digits_lt_base',
    fun h => ⟨_, by rw [a, digits_ofDigits _ (by decide) _ h fun h => getLast_digit_ne_zero _ (mt (· ▸ rfl) h), ofDigits_digits]⟩⟩ (by simpa using (key (2 * n) n (by omega)).2.symm)
