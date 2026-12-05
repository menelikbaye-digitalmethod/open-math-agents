import OMAReductions.R_oeis_a109095_R1
import Mathlib

/-! From `N! = a! b!` we get `(b+1)(b+2)⋯N = a!`. If `N ≥ 2b` this product has at least `a`
factors, each larger than `a`, so `a! ≤ a^a < (b+1)^a ≤ (b+1)^(N-b)`, a contradiction.
If `N = b + 1` the product is just `N`. -/

theorem OMA.solution : OMA.R_oeis_a109095_R1.H1 := by
  intro N a b ha _ hb hbN h hab
  have e := Nat.factorial_mul_ascFactorial b (N - b)
  rw [Nat.add_sub_cancel' hbN.le, h, mul_comm] at e
  have hasc := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) e
  refine ⟨?_, fun hN => ?_⟩
  · by_contra
    have := hasc ▸ Nat.pow_succ_le_ascFactorial (b + 1) (N - b)
    have := Nat.factorial_le_pow a
    have := Nat.pow_lt_pow_left (show a < b + 1 by omega) (show a ≠ 0 by omega)
    have := Nat.pow_le_pow_right (show 0 < b + 1 by omega) (show a ≤ N - b by omega)
    omega
  · subst hN
    simp [Nat.ascFactorial] at hasc
    omega
