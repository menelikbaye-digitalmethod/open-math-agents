import OMAReductions.R_oeis_a254130_R1

/-!
# oeis-a254130.R1.H1: 16 is an exclusionary factorial index

16! = 20922789888000 has no digit 1 and no digit 6.
-/

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  show ∀ d : ℕ, d ∈ Nat.digits 10 16 → d ∉ Nat.digits 10 (Nat.factorial 16)
  have hf : Nat.factorial 16 = 20922789888000 := by decide
  rw [hf]
  norm_num
