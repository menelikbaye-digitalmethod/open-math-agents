import OMAStatements.S_oeis_a066885

open OMA.S_oeis_a066885 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066885.main := by
  have g (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ]; linarith
  refine fun p _ _ => ⟨g _, fun σ _ => ?_⟩
  have := g p
  simp only [entry, Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp σ (·.val),
    Fin.sum_univ_eq_sum_range (·), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_range, smul_eq_mul, mul_one] at *
  nlinarith
