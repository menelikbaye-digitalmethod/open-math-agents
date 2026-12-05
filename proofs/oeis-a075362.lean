import OMAStatements.S_oeis_a075362

-- Closed form of 6 * sum_{k<=q} (m-k)k by induction on q, then the antidiagonal filter is range (m/2+1).
open OMA.S_oeis_a075362 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a075362.main := by
  have h : ∀ m q, q ≤ m → 6 * ∑ k ∈ range (q + 1), (m - k) * k + q * (q + 1) * (2 * q + 1) = 3 * m * q * (q + 1) := by
    intro m q hq
    induction' q with q ih
    · simp
    rw [sum_range_succ]; have := ih (by omega); zify [hq] at *; linarith
  intro n _
  have := h (n + 1) ((n + 1) / 2) (by omega)
  have e : antidiag (n + 1) = ∑ k ∈ range ((n + 1) / 2 + 1), (n + 1 - k) * k := by
    rw [antidiag, ← sum_filter]; congr 1; ext; simp; omega
  rw [← e] at this
  obtain ⟨t, rfl | rfl⟩ := n.even_or_odd' <;> simp [a023855, Nat.mul_add_div, show (2*t+1+1)/2 = t+1 by omega] at this ⊢ <;> symm <;> apply Nat.div_eq_of_eq_mul_left <;> linarith
