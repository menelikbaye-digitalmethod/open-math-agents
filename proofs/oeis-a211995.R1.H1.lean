import OMAReductions.R_oeis_a211995_R1

/-!
Step oeis-a211995.R1.H1: the finite range `n ≤ 42`.

`a n = 7 ^ n / 2 ^ n % 2 ^ n` is plain natural-number arithmetic, so the kernel evaluates all
forty values in `Finset.Icc 3 42` at once and `decide +kernel` settles the range; `2 < n` gives the
lower bound.
-/

open OMA.S_oeis_a211995

theorem OMA.solution : OMA.R_oeis_a211995_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 3 42, 0 < a n := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)
