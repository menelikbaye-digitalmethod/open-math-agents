import OMAReductions.R_oeis_a351927_R1

/-!
Step oeis-a351927.R1.H1: the finite range `n ≤ 55`.

`2 ^ n` written in base 3 contains the digit 0 for every `n` with `16 ≤ n ≤ 55`.  The range is
finite and `Nat.digits` is cheap for the kernel, so one `decide +kernel` over `Finset.Icc 16 55`
settles it; `15 < n` supplies the lower bound.
-/

open OMA.S_oeis_a351927

theorem OMA.solution : OMA.R_oeis_a351927_R1.H1 := by
  intro n h1 h2
  have h : ∀ n ∈ Finset.Icc 16 55, 0 ∈ Nat.digits 3 (2 ^ n) := by decide +kernel
  exact h n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)

-- ci: re-request check-proof (the empty re-attempt commits do not match the proofs/** path filter)
