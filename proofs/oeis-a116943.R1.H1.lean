import OMAReductions.R_oeis_a116943_R1

/-!
Step oeis-a116943.R1.H1: the finite range `n ≤ 48`.

`a n` counts the digit `4`, plus a trailing `3`, in the base-5 expansion of `2 ^ n`.  `Nat.digits`
is cheap for the kernel, so one `decide +kernel` over `Finset.Icc 9 48` closes the range; `9 ≤ n`
gives the lower bound.
-/

open OMA.S_oeis_a116943

theorem OMA.solution : OMA.R_oeis_a116943_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 9 48, 0 < a n := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨h2, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)
