import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-! Verify the paired invariant in `ZMod 3`, then clear denominators in the tangent recurrence. -/

open Arxiv.«2607.05739»

theorem OMA.solution : type_of% @Arxiv.«2607.05739».x_succ := by
  rintro n -
  have S n : A (n + 1) = A n - (n + 1) * B n ∧ B (n + 1) = B n + (n + 1) * A n := by
    simp [A, B, gaussProd, Finset.prod_Icc_succ_top]
    grind
  have I : (A n : ZMod 3) ≠ 0 ∧ (B n : ZMod 3) = n * (2 - n) * A n := by
    induction n with
    | zero => simp [A, B, gaussProd]
    | succ n ih =>
      push_cast [S]
      generalize (A n : ZMod 3) = a, (B n : ZMod 3) = b, (n : ZMod 3) = c at *
      clear S
      decide +revert
  have h : (A n : ℚ) ≠ 0 := fun h => I.1 (Int.cast_eq_zero.1 h ▸ rfl)
  simp [x, S]
  field_simp
