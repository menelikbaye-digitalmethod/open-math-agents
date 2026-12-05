import OMAReductions.R_oeis_a100949_R1

/-!
Step oeis-a100949.R1.H1: the finite range `n ≤ 50`.

The sequence value is computable directly and the range is finite, so the kernel evaluates every
`a n` for `11 ≤ n ≤ 50` in one `decide +kernel`; the lower bound `10 < n` supplies the
rest of the range.
-/

open OMA.S_oeis_a100949

theorem OMA.solution : OMA.R_oeis_a100949_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 11 50, 0 < a n := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)
