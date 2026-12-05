import OMAReductions.R_oeis_a271983_R1

-- Step oeis-a271983.R1.H1: hypothesis H1 of reduction oeis-a271983.R1
-- Credit: @BAIPIAOKER
-- H1 := ∀ n m : ℕ, n ≠ m → Nat.totient n = Nat.totient m →     (∀ k : ℕ, Nat.totient k = Nat.totient n → k = n ∨ k = m) → (n % 4 ≠ 0 ∨ m % 4 ≠ 0) →     (Odd n ∧ Even m) ∨ (Even n ∧ Odd m)

theorem OMA.solution : OMA.R_oeis_a271983_R1.H1 := by
  intro n m _ htot fiber mod_four
  have find_odd (x : ℕ) (hx : x.totient = n.totient) (h4 : x % 4 ≠ 0) :
      ∃ a : ℕ, a % 2 = 1 ∧ a.totient = n.totient := by
    by_cases h : x % 2 = 1
    · exact ⟨x, h, hx⟩
    · have ha : (x / 2) % 2 = 1 := by omega
      have hd : 2 * (x / 2) = x := by omega
      refine ⟨x / 2, ha, ?_⟩
      rw [← Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr ha), hd]
      exact hx
  obtain ⟨a, ha, hfa⟩ := mod_four.elim (find_odd n rfl) (find_odd m htot.symm)
  have h_even := fiber (2 * a) ((Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr ha)).trans hfa)
  simp only [Nat.odd_iff, Nat.even_iff]
  rcases fiber a hfa with hn | hm <;> rcases h_even with hn' | hm' <;> omega
