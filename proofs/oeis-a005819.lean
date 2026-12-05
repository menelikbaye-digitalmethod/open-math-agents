import OMAStatements.S_oeis_a005819

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a005819.main := by
  intro n hn
  have h1 : n ≠ 1 := by omega
  unfold OMA.S_oeis_a005819.a
  rw [if_neg h1]
  have hpos : 1 ≤ ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i := by
    calc 1 ≤ (n - 1 + 1) * Nat.totient 1 := by
          rw [Nat.totient_one]; omega
      _ ≤ _ := Finset.single_le_sum
          (f := fun i => (n - i + 1) * Nat.totient i)
          (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)
  omega
