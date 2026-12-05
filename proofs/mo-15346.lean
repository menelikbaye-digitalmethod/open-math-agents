import OMAStatements.S_mo_15346

open OMA.S_mo_15346

private theorem weights (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (i+1), f k) =
    ∑ k ∈ Finset.range m, ((m-k : ℕ) : ℝ) * f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ k ∈ Finset.range m, ((m-k : ℕ) : ℝ) * f k) +
            ((∑ k ∈ Finset.range m, f k) + f m) := by
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ f m]
      _ = (∑ k ∈ Finset.range m, ((m+1-k : ℕ) : ℝ) * f k) + f m := by
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.1 hk
        rw [show m+1-k = (m-k)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      _ = _ := by
        rw [Finset.sum_range_succ]
        simp

theorem OMA.solution : type_of% @OMA.S_mo_15346.main := by
  intro n m y
  exact weights (fun k => binomialMass n k y) m