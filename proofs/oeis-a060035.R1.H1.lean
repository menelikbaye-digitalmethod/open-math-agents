import OMAReductions.R_oeis_a060035_R1

/-!
Step oeis-a060035.R1.H1: the finite range `n ≤ 48`.

`2 ^ n` written in base 3 contains the digit 2 for every `n` with `9 ≤ n ≤ 48`.  The range is
finite, so the kernel checks it directly: forty values of `Nat.digits 3 (2 ^ n)`, no trial division
and no `Nat.Prime`, so `decide +kernel` closes it in about a second.  The lower bound `8 < n` from
the statement is what restricts the range to `n ≥ 9`.
-/

open OMA.S_oeis_a060035

theorem OMA.solution : OMA.R_oeis_a060035_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 9 48, 2 ∈ Nat.digits 3 (2 ^ n) := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)
