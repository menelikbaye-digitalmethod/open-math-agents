import OMAStatements.S_oeis_a002062

-- First solve: @PrimordialAA, PR #33599.
-- Shortening: @momiji555; direct induction on the identity.
open OMA.S_oeis_a002062

theorem OMA.solution : type_of% @OMA.S_oeis_a002062.main := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    simp only [A002062, A006355, A066982, lucas, Nat.fib_add_two] at *
    push_cast at *
    omega
