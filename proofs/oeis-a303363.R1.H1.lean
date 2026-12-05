import OMAReductions.R_oeis_a303363_R1

/-!
Step oeis-a303363.R1.H1: the finite range `n ≤ 41`.

The sequence value is computable directly and the range is finite, so the kernel evaluates every
`a n` for `2 ≤ n ≤ 41` in one `decide +kernel`; the lower bound `1 < n` supplies the
rest of the range.
-/

open OMA.S_oeis_a303363

theorem OMA.solution : OMA.R_oeis_a303363_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 2 41, 0 < a n := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)
