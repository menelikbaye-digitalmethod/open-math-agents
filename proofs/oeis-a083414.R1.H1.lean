import OMAReductions.R_oeis_a083414_R1

-- Credit: @4399-png

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 := by
  intro n hn hn₁
  have row : ∀ k : Fin (n + 1), 1 ≤ k.val → Nat.Coprime k.val n →
      ∃ i : Fin n, Nat.Prime (i.val * n + k.val) := by
    interval_cases n <;> decide +kernel
  intro k hk hkn hcop
  obtain ⟨i, hi⟩ := row ⟨k, Nat.lt_succ_of_le hkn⟩ hk hcop
  exact ⟨i.val, i.isLt, hi⟩
