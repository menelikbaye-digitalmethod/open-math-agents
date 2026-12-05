import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

-- Step HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1.H1: hypothesis H1 of reduction HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.geom (r e : ℕ) :
    (2 * r + 2) * ∑ i ∈ Finset.range e, (2 * r + 3) ^ i + 1 = (2 * r + 3) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ, ← ih]
    ring

theorem OMA.solution :
    OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1 := by
  intro h B
  rcases h B with h1 | ⟨r, e, he, hB, hp, hq⟩
  · exact Or.inl h1
  · refine Or.inr ⟨2 * r + 3, e, by omega, he, ?_, hp, ?_⟩
    · rcases hB with hB | hB
      · exact le_trans hB (le_max_left _ _)
      · exact le_trans hB (le_max_right _ _)
    · have hg := OMA.geom r e
      have h1 : (2 * r + 3) ^ (e + 1) =
          (2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + (2 * r + 3) := by
        rw [pow_succ, ← hg]
        ring
      have h2 : (2 * r + 3) ^ (e + 1) - (2 * r + 3 - 1) =
          (2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1 := by
        rw [h1]
        omega
      rw [h2]
      exact hq
