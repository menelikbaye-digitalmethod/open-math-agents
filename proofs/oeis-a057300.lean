import OMAStatements.S_oeis_a057300

open OMA.S_oeis_a057300 in
theorem OMA.solution : type_of% @OMA.S_oeis_a057300.main := by
  have u (n) : a n = 4 * a (n / 4) + swapDigit (n % 4) := by rw [a]; split; simp_all [a, swapDigit]; rfl
  suffices ∀ n e, a (2 * n + e % 2) + 2 * a n = 5 * n + 2 * (e % 2) from fun n => ⟨this n 0, this n 1⟩
  refine fun n => n.strong_induction_on fun n ih e => ?_
  rw [u, swapDigit, show (2*n+e%2)/4 = n/2 by omega]
  rcases n.eq_zero_or_pos with rfl | h
  · simp [a]; omega
  · have := n.div_add_mod 2 ▸ ih (n/2) (by omega) n; omega
